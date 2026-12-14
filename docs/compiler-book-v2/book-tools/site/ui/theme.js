/* Synchronous to avoid a light flash. The accepted preview's preference carries over. */
(() => {
  const root = document.documentElement;
  const key = 'slean-ch1-mode';
  const system = matchMedia('(prefers-color-scheme: dark)');
  let preference;
  try { preference = localStorage.getItem(key); } catch { /* Opaque frame. */ }
  if (!['light', 'dark'].includes(preference)) preference = null;
  function sync() {
    root.dataset.theme = preference || (system.matches ? 'dark' : 'light');
    root.style.colorScheme = root.dataset.theme;
    document.dispatchEvent(new Event('book-theme-change'));
  }
  sync();
  system.addEventListener?.('change', () => { if (!preference) sync(); });
  window.chapterAppearance = {toggle() {
    preference = root.dataset.theme === 'dark' ? 'light' : 'dark';
    try { localStorage.setItem(key, preference); } catch { /* Use the in-memory choice. */ }
    sync();
    return preference;
  }};
})();
