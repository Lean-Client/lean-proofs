// Small shared UI elements. Icon names are internal, never supplied by a program or wallet.
const paths = {
  handover: '<circle cx="6" cy="6" r="2.5"/><circle cx="18" cy="6" r="2.5"/><circle cx="6" cy="18" r="2.5"/><path d="M6 8.5v7m12-7v.5a3 3 0 0 1-3 3H9a3 3 0 0 0-3 3"/>',
  warning: '<path d="M10.4 4.1a1.86 1.86 0 0 1 3.2 0l8.05 14A1.9 1.9 0 0 1 20 21H4a1.9 1.9 0 0 1-1.65-2.9zM12 9v5m0 3h.01"/>',
  star: '<path d="m12 2.7 2.86 6.06 6.7.82-4.96 4.7 1.26 6.74L12 17.7l-5.86 3.32 1.26-6.74-4.96-4.7 6.7-.82Z"/>',
  calendar: '<rect x="3" y="5" width="18" height="16" rx="3"/><path d="M7 3v4m10-4v4M3 10h18M8 14h2m3 0h2m-7 3h2"/>',
  grid: '<rect x="3" y="3" width="7" height="7" rx="1.4"/><rect x="14" y="3" width="7" height="7" rx="1.4"/><rect x="3" y="14" width="7" height="7" rx="1.4"/><rect x="14" y="14" width="7" height="7" rx="1.4"/>',
  list: '<path d="M8 5h13M8 12h13M8 19h13M3 5h.5M3 12h.5M3 19h.5"/>',
  sort: '<path d="M8 20V4L4 8m12-4v16l4-4"/>',
  search: '<circle cx="10.5" cy="10.5" r="6.9"/><path d="m16 16 5 5"/>',
  plus: '<path d="M12 4v16M4 12h16"/>',
  book: '<path d="M12 6C9 4 6 4 2 5v14c4-1 7-1 10 1 3-2 6-2 10-1V5c-4-1-7-1-10 1v14"/>',
  wallet: '<path d="M20 8H5a2 2 0 0 1 0-4h12v4M3 6v12a2 2 0 0 0 2 2h15V8M21 12h-5v4h5z"/>',
  arrow: '<path d="M4 12h16m-7-7 7 7-7 7"/>',
  chevron: '<path d="m9 5 7 7-7 7"/>',
  down: '<path d="m6 9 6 6 6-6"/>',
  moon: '<path d="M21 13A9 9 0 0 1 11 3a9 9 0 1 0 10 10Z"/>',
  sun: '<circle cx="12" cy="12" r="4"/><path d="M12 2v2m0 16v2M2 12h2m16 0h2M5 5l1.5 1.5m11 11L19 19M5 19l1.5-1.5m11-11L19 5"/>',
  copy: '<rect x="8" y="8" width="12" height="13" rx="2"/><path d="M15 5V4a1 1 0 0 0-1-1H5a2 2 0 0 0-2 2v10a1 1 0 0 0 1 1h1"/>',
  check: '<path d="m4 12 5 5L20 6"/>',
  clock: '<circle cx="12" cy="12" r="9"/><path d="M12 6v6l4 2"/>',
  filter: '<path d="M3 6h10m4 0h4M3 18h5m4 0h9"/><circle cx="15" cy="6" r="2"/><circle cx="10" cy="18" r="2"/>',
  empty: '<path d="M3 12 7 5h10l4 7v7H3zM3 12h5l2 3h4l2-3h5"/>',
};
export function icon(name) {
  return `<svg class="ico" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">${paths[name]}</svg>`;
}
