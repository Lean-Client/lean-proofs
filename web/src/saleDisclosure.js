// One disclosure at a time, anchored to its card. Warnings can be previewed
// without a click. Activating the trigger keeps the panel open for reading.
let current;
function dismiss() {
  if (!current) return;
  const {button, panel, listeners, timer} = current;
  current = null;
  clearTimeout(timer);
  listeners.abort();
  button.setAttribute("aria-expanded", "false");
  panel.hidden = true;
}
function reveal(button, pinned) {
  if (current?.button === button) {
    clearTimeout(current.timer);
    current.pinned ||= pinned;
    return;
  }
  dismiss();
  const panel = document.getElementById(button.getAttribute("aria-controls"));
  if (!panel) return;
  const listeners = new AbortController(), options = {signal:listeners.signal};
  const entry = current = {button,panel,pinned,listeners};
  button.setAttribute("aria-expanded","true");
  panel.hidden = false;
  const position = () => {
    if (!button.isConnected) return dismiss();
    const target = button.getBoundingClientRect(), parent = panel.offsetParent.getBoundingClientRect();
    const gap = 6;
    const top = document.getElementById("lbrowse")?.getBoundingClientRect().bottom || 80;
    const space = window.innerHeight - target.bottom - gap - 12;
    const above = target.top - top - gap - 8;
    const up = space < panel.scrollHeight && above > space;
    panel.style.maxHeight = Math.max(108, Math.min(window.innerHeight * .58, up ? above : space))+"px";
    panel.style.top = ((up ? target.top - panel.offsetHeight - gap : target.bottom + gap) - parent.top)+"px";
  };
  position();
  const outside = e => { if (!button.contains(e.target) && !panel.contains(e.target)) dismiss(); };
  document.addEventListener("pointerdown", outside, {...options,capture:true});
  document.addEventListener("focusin", outside, options);
  document.addEventListener("keydown", e => {
    if (e.key !== "Escape") return;
    if (panel.contains(document.activeElement)) button.focus({preventScroll:true});
    dismiss();
  },options);
  window.addEventListener("resize",position,options);
  const leave = () => {
    if (!entry.pinned) entry.timer = setTimeout(()=>{if (current === entry && !entry.pinned) dismiss();},140);
  };
  panel.addEventListener("pointerenter",()=>clearTimeout(entry.timer),options);
  panel.addEventListener("pointerleave",leave,options);
  button.addEventListener("pointerleave",leave,options);
}

export function wireDisclosures(root) {
  for (const button of root.querySelectorAll("[data-sale-warning],[data-sale-info]")) {
    if (button.hasAttribute("data-sale-warning")) {
      button.onpointerenter = e => {
        if (e.pointerType === "mouse" && !current?.pinned) reveal(button,false);
      };
      button.onfocus = () => { if (button.matches(":focus-visible")) reveal(button,false); };
    }
    button.onclick = () => {
      if (current?.button === button && current.pinned) dismiss();
      else reveal(button,true);
    };
  }
}

// Use semantic IDs, not a DOM position. A new warning can appear during a
// refresh and a sale can change phase, destination or available actions.
function action(item) {
  return item.getAttribute("aria-controls") || item.href ||
    (item.dataset.follow && "star") || (item.dataset.calendar && "calendar");
}
export function beforeSaleRefresh(root) {
  const open = current && root.contains(current.button) ? current : null;
  const focused = root.contains(document.activeElement) ? document.activeElement : null;
  const id = open?.button.getAttribute("aria-controls");
  const address = focused?.closest(".sale-tile")?.dataset.sale;
  const key = address && action(focused);
  if (open || !current?.button.isConnected) dismiss();
  return () => {
    if (id && (open.pinned || focused)) {
      const button = root.querySelector('[aria-controls="'+id+'"]');
      if (button) reveal(button,open.pinned);
    }
    if (key) {
      const tile = root.querySelector('[data-sale="'+address+'"]');
      const target = tile && [...tile.querySelectorAll("a,button")].find(item=>action(item)===key);
      target?.focus({preventScroll:true});
    }
  };
}
