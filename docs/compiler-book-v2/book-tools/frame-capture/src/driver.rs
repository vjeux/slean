//! Local-only WebDriver transport, adapted from the Chapter 1 capture driver. Browser cache is read-only;
//! temporary paths are private to this run. Do not disable Chromium's sandbox.
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    fs,
    io::{BufRead, BufReader, Read, Write},
    net::TcpStream,
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    time::Duration,
};
pub struct Driver {
    child: Child,
    port: u16,
    id: String,
    run: PathBuf,
    pub version: String,
}
impl Drop for Driver {
    fn drop(&mut self) {
        if !self.id.is_empty() {
            let _ = self.cmd("DELETE", "", None);
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
        let _ = fs::remove_dir_all(&self.run);
    }
}
impl Driver {
    pub fn start(cache: &Path) -> Result<Self> {
        let run = std::env::temp_dir().join(format!("fc-{}", std::process::id()));
        fs::create_dir(&run).context("private browser scratch path must not already exist")?;
        for sub in ["h", "k", "c", "r", "t"] {
            fs::create_dir(run.join(sub))?;
        }
        let child = Command::new(cache.join("chromedriver-linux64/chromedriver"))
            .arg("--port=0")
            .env("LD_LIBRARY_PATH", cache.join("libroot/usr/lib64"))
            .env("HOME", run.join("h"))
            .env("XDG_CACHE_HOME", run.join("k"))
            .env("XDG_CONFIG_HOME", run.join("c"))
            .env("XDG_RUNTIME_DIR", run.join("r"))
            .env("TMPDIR", run.join("t"))
            .current_dir(&run)
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .context("start local ChromeDriver (BOOK_CHROME_CACHE)")?;
        let mut b = Self {
            child,
            port: 0,
            id: String::new(),
            run,
            version: String::new(),
        };
        let mut out = BufReader::new(b.child.stdout.take().unwrap());
        let mut line = String::new();
        loop {
            line.clear();
            ensure!(
                out.read_line(&mut line)? > 0,
                "ChromeDriver exited before announcing port"
            );
            if let Some(p) = line.split("started successfully on port ").nth(1) {
                b.port = p.trim_end().trim_end_matches('.').parse()?;
                break;
            }
        }
        let res=b.request("POST","/session",Some(json!({"capabilities":{"alwaysMatch":{"browserName":"chrome","goog:loggingPrefs":{"browser":"ALL","performance":"ALL"},"goog:chromeOptions":{"binary":cache.join("chrome-linux64/chrome"),"args":[format!("--user-data-dir={}",b.run.join("p").display()),"--headless","--remote-debugging-pipe","--disable-gpu","--disable-background-networking","--disable-component-update","--disable-sync","--no-first-run"]}}}})))?;
        b.id = res["sessionId"]
            .as_str()
            .context("missing WebDriver session")?
            .into();
        b.version = res["capabilities"]["browserVersion"]
            .as_str()
            .context("missing version")?
            .into();
        b.cmd(
            "POST",
            "/timeouts",
            Some(json!({"script":12000,"pageLoad":30000})),
        )?;
        b.cdp("Network.enable", json!({}))?;
        b.cdp(
            "Network.setBlockedURLs",
            json!({"urls":["http://*","https://*","ws://*","wss://*","ftp://*"]}),
        )?;
        b.cdp("DOM.enable", json!({}))?;
        b.cdp("Animation.enable", json!({}))?;
        b.cdp("Animation.setPlaybackRate", json!({"playbackRate":0}))?;
        b.go("about:blank")?;
        b.logs("browser")?;
        b.logs("performance")?;
        Ok(b)
    }
    fn request(&self, m: &str, p: &str, body: Option<Value>) -> Result<Value> {
        let mut sock = TcpStream::connect((std::net::Ipv4Addr::LOCALHOST, self.port))?;
        sock.set_read_timeout(Some(Duration::from_secs(40)))?;
        let s = body.map(|v| v.to_string()).unwrap_or_default();
        write!(
            sock,
            "{m} {p} HTTP/1.1\r\nHost: localhost:{}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{s}",
            self.port,
            s.len()
        )?;
        let mut r = BufReader::new(sock);
        let mut s = String::new();
        let mut length = None;
        loop {
            s.clear();
            if r.read_line(&mut s)? == 0 || s == "\r\n" {
                break;
            }
            if let Some(n) = s.to_ascii_lowercase().strip_prefix("content-length:") {
                length = Some(n.trim().parse::<usize>()?);
            }
        }
        let mut data = Vec::new();
        if let Some(n) = length {
            data.resize(n, 0);
            r.read_exact(&mut data)?;
        } else {
            r.read_to_end(&mut data)?;
        }
        let v: Value = serde_json::from_slice(&data).context("ChromeDriver response")?;
        if v["value"]["error"].is_string() {
            bail!("WebDriver {p}: {}", v["value"]["message"])
        }
        Ok(v["value"].clone())
    }
    pub fn cmd(&self, m: &str, p: &str, body: Option<Value>) -> Result<Value> {
        self.request(m, &format!("/session/{}{p}", self.id), body)
    }
    pub fn cdp(&self, m: &str, params: Value) -> Result<Value> {
        self.cmd(
            "POST",
            "/goog/cdp/execute",
            Some(json!({"cmd":m,"params":params})),
        )
    }
    pub fn js(&self, s: &str, a: Value) -> Result<Value> {
        self.cmd("POST", "/execute/sync", Some(json!({"script":s,"args":a})))
    }
    pub fn asynchronous(&self, s: &str, a: Value) -> Result<Value> {
        self.cmd("POST", "/execute/async", Some(json!({"script":s,"args":a})))
    }
    pub fn go(&self, u: &str) -> Result<()> {
        self.cmd("POST", "/url", Some(json!({"url":u})))?;
        Ok(())
    }
    pub fn paint(&self) -> Result<()> {
        self.asynchronous("const done=arguments[arguments.length-1];document.fonts.ready.then(()=>requestAnimationFrame(()=>requestAnimationFrame(()=>done(true))));",json!([]))?;
        Ok(())
    }
    pub fn viewport(&self, w: u32) -> Result<()> {
        self.cdp("Emulation.setDeviceMetricsOverride",json!({"width":w,"height":if w==390{844}else{1000},"deviceScaleFactor":1,"mobile":false}))?;
        self.cdp("Emulation.setEmulatedMedia",json!({"features":[{"name":"prefers-color-scheme","value":if w==390{"dark"}else{"light"}},{"name":"prefers-reduced-motion","value":"reduce"}]}))?;
        Ok(())
    }
    fn logs(&self, kind: &str) -> Result<Vec<Value>> {
        Ok(self
            .cmd("POST", "/se/log", Some(json!({"type":kind})))?
            .as_array()
            .context("logs")?
            .clone())
    }
    pub fn offline(&self, document: &str) -> Result<()> {
        for item in self.logs("performance")? {
            let v: Value = serde_json::from_str(item["message"].as_str().context("log message")?)?;
            let m = &v["message"];
            let p = &m["params"];
            match m["method"].as_str() {
                Some("Network.requestWillBeSent" | "Network.webSocketCreated") => {
                    let u = p["request"]["url"]
                        .as_str()
                        .or(p["url"].as_str())
                        .unwrap_or("");
                    ensure!(
                        (p["type"] == "Document" && u == document)
                            || u.starts_with("data:")
                            || u.starts_with("about:")
                            || u.starts_with("blob:"),
                        "unexpected runtime request {u:.200}"
                    )
                }
                Some("Network.loadingFailed") if p["canceled"] != true => {
                    bail!("failed runtime request: {}", p["errorText"])
                }
                _ => (),
            }
        }
        for l in self.logs("browser")? {
            ensure!(l["level"] != "SEVERE", "browser error {}", l["message"]);
        }
        Ok(())
    }
}
