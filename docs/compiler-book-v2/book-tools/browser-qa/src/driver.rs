//! Local-only W3C WebDriver transport. The only TCP connection the driver makes
//! is to the loopback ChromeDriver child it just started.
use super::*;
use base64::prelude::*;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::process::{Child, Command, Stdio};
use std::time::Duration;

// Chrome's SingletonSocket is a Unix socket: a long TMPDIR exceeds sun_path.
// Only this 0700 per-process directory lives outside of the owned QA tree.
struct SocketTemp(std::path::PathBuf);
impl SocketTemp {
    fn create() -> R<Self> {
        use std::os::unix::fs::DirBuilderExt;
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)?
            .as_nanos();
        let path = PathBuf::from(format!("/tmp/c1q-{}-{nonce:x}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&path)?;
        Ok(Self(path))
    }
}
impl Drop for SocketTemp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
pub struct Driver {
    _socket_tmp: SocketTemp,
    child: Child,
    port: u16,
    id: String,
    pub reduced: bool,
    pub version: String,
    pub clicks: usize,
}
impl Drop for Driver {
    fn drop(&mut self) {
        if !self.id.is_empty() {
            let _ = self.cmd("DELETE", "", None);
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
impl Driver {
    pub fn start(qa: &Path) -> R<Self> {
        Self::launch(qa, false)
    }
    pub fn launch(qa: &Path, reduced: bool) -> R<Self> {
        let socket_tmp = SocketTemp::create()?;
        let run = qa
            .join("run")
            .join(format!("{}-{reduced}", std::process::id()));
        for sub in ["home", "cache", "config", "tmp", "runtime", "profile"] {
            fs::create_dir_all(run.join(sub))?;
        }
        let mut child = Command::new(Path::new(PORTABLE).join("chromedriver-linux64/chromedriver"))
            .arg("--port=0")
            .arg(format!(
                "--log-path={}",
                run.join("driver-details.log").display()
            ))
            .env(
                "LD_LIBRARY_PATH",
                Path::new(PORTABLE).join("libroot/usr/lib64"),
            )
            .env("HOME", run.join("home"))
            .env("XDG_CACHE_HOME", run.join("cache"))
            .env("XDG_CONFIG_HOME", run.join("config"))
            .env("XDG_RUNTIME_DIR", run.join("runtime"))
            .env("TMPDIR", &socket_tmp.0)
            .stdout(Stdio::piped())
            .stderr(fs::File::create(run.join("driver.log"))?)
            .spawn()?;
        let mut out = BufReader::new(child.stdout.take().unwrap());
        let mut line = String::new();
        let port = loop {
            line.clear();
            if out.read_line(&mut line)? == 0 {
                return Err("ChromeDriver exited before announcing loopback port".into());
            }
            if let Some(p) = line.split("started successfully on port ").nth(1) {
                break p.trim().trim_end_matches('.').parse()?;
            }
        };
        let mut b = Self {
            reduced,
            _socket_tmp: socket_tmp,
            child,
            port,
            id: String::new(),
            version: String::new(),
            clicks: 0,
        };
        let res=b.request("POST","/session",Some(json!({"capabilities":{"alwaysMatch":{
   "browserName":"chrome", "goog:loggingPrefs":{"browser":"ALL","performance":"ALL"},
   "goog:chromeOptions":{"binary":Path::new(PORTABLE).join("chrome-linux64/chrome"),"args":[format!("--user-data-dir={}",run.join("profile").display()),"--remote-debugging-pipe","--headless","--disable-gpu","--disable-background-networking","--disable-component-update","--disable-sync","--no-first-run",if reduced{"--force-prefers-reduced-motion"}else{"--force-prefers-no-preference"}],"excludeSwitches":["disable-popup-blocking"]}}}})))?;
        b.id = text(&res["sessionId"])?;
        b.version = text(&res["capabilities"]["browserVersion"])?;
        b.cmd(
            "POST",
            "/timeouts",
            Some(json!({"script":8000,"pageLoad":20000,"implicit":0})),
        )?;
        b.cdp("Network.enable", json!({}))?;
        b.cdp(
            "Network.setBlockedURLs",
            json!({"urls":["http://*","https://*","ws://*","wss://*","ftp://*"]}),
        )?;
        b.cdp("Page.addScriptToEvaluateOnNewDocument",json!({"source":r#"globalThis.__bookQaErr=[];addEventListener('error',e=>{if(e.message||e.target?.src||e.target?.href)__bookQaErr.push(String(e.message||e.target.src||e.target.href))},true);addEventListener('unhandledrejection',e=>__bookQaErr.push(String(e.reason)));"#}))?;
        b.go("about:blank")?;
        b.logs("performance")?;
        b.logs("browser")?; // discard Chrome's own new-tab startup before observing the book
        Ok(b)
    }
    fn request(&self, m: &str, path: &str, body: Option<Value>) -> R<Value> {
        let mut socket = TcpStream::connect((std::net::Ipv4Addr::LOCALHOST, self.port))?;
        socket.set_read_timeout(Some(Duration::from_secs(28)))?;
        let data = body.map(|v| v.to_string()).unwrap_or_default();
        write!(socket,"{m} {path} HTTP/1.1\r\nHost: localhost:{}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{data}",self.port,data.len())?;
        let mut resp = BufReader::new(socket);
        let mut headers = String::new();
        let mut n = None;
        loop {
            headers.clear();
            if resp.read_line(&mut headers)? == 0 || headers == "\r\n" {
                break;
            }
            if let Some(l) = headers.to_ascii_lowercase().strip_prefix("content-length:") {
                n = Some(l.trim().parse::<usize>()?);
            }
        }
        let mut bytes = Vec::new();
        if let Some(n) = n {
            bytes.resize(n, 0);
            resp.read_exact(&mut bytes)?;
        } else {
            resp.read_to_end(&mut bytes)?;
        }
        let v: Value =
            serde_json::from_slice(&bytes).map_err(|e| format!("WebDriver {path}: {e}"))?;
        let answer = &v["value"];
        if !answer["error"].is_null() {
            return Err(format!(
                "WebDriver {path}: {}",
                answer["message"].as_str().unwrap_or("error")
            )
            .into());
        }
        Ok(answer.clone())
    }
    pub fn cmd(&self, m: &str, p: &str, b: Option<Value>) -> R<Value> {
        self.request(m, &format!("/session/{}{p}", self.id), b)
    }
    pub fn cdp(&self, name: &str, params: Value) -> R<Value> {
        self.cmd(
            "POST",
            "/goog/cdp/execute",
            Some(json!({"cmd":name,"params":params})),
        )
    }
    pub fn js(&self, s: &str, args: Value) -> R<Value> {
        self.cmd(
            "POST",
            "/execute/sync",
            Some(json!({"script":s,"args":args})),
        )
    }
    pub fn async_js(&self, s: &str, args: Value) -> R<Value> {
        self.cmd(
            "POST",
            "/execute/async",
            Some(json!({"script":s,"args":args})),
        )
    }
    pub fn paint(&self) -> R<()> {
        self.async_js("const done=arguments[arguments.length-1];document.fonts.ready.then(()=>requestAnimationFrame(()=>requestAnimationFrame(()=>done(true))));",json!([]))?;
        Ok(())
    }
    pub fn viewport(&self, w: u32) -> R<()> {
        self.cdp(
            "Emulation.setDeviceMetricsOverride",
            json!({"width":w,"height":if w<700{844}else{1000},"deviceScaleFactor":1,"mobile":false}),
        )?;
        Ok(())
    }
    pub fn go(&self, url: &str) -> R<()> {
        self.cmd("POST", "/url", Some(json!({"url":url})))?;
        Ok(())
    }
    pub fn click(&mut self, e: Value) -> R<()> {
        let id = text(&e["element-6066-11e4-a52e-4f735466cecf"])?;
        self.js("arguments[0].scrollIntoView({block:'center',inline:'nearest',behavior:'instant'});return true",json!([e]))?;
        self.cmd("POST", &format!("/element/{id}/click"), Some(json!({})))?;
        self.clicks += 1;
        Ok(())
    }
    pub fn shot(&self, p: &Path) -> R<()> {
        let b = self.cmd("GET", "/screenshot", None)?;
        let png = BASE64_STANDARD.decode(text(&b)?)?;
        if !png.starts_with(b"\x89PNG\r\n\x1a\n") {
            return Err("screenshot not PNG".into());
        }
        fs::write(p, png)?;
        Ok(())
    }
    pub fn logs(&self, kind: &str) -> R<Vec<Value>> {
        let v = self.cmd("POST", "/se/log", Some(json!({"type":kind})))?;
        Ok(v.as_array().ok_or("expected log array")?.clone())
    }
}
