const svg = body => `<svg width="18" height="18" viewBox="0 0 18 18" aria-hidden="true">${body}</svg>`;
const arrow = `<path d="M3 7h7.5a4 4 0 0 1 0 8H7" fill="none" stroke="#2b5fa8" stroke-width="2"/><path d="M6.5 2.5 2 7l4.500 4.500z" fill="#2b5fa8"/>`;
export const icons = {
  run: svg(`<circle cx="9" cy="9" r="8" fill="#2fa32f"/><path d="M6.800 4.800 13 9l-6.200 4.200z" fill="#fff"/>`),
  stop: svg(`<circle cx="9" cy="9" r="8" fill="#cc2a2a"/><path d="M6 6l6 6M12 6l-6 6" stroke="#fff" stroke-width="2.200"/>`),
  save: svg(`<path d="M2 2h11l3 3v11H2z" fill="#4a6fa5"/><path d="M5 2h7v5H5z" fill="#e8eef7"/><path d="M4.500 10h9v6h-9z" fill="#fff"/><path d="M9.500 3h1.500v3H9.500z" fill="#4a6fa5"/>`),
  blank: svg(`<path d="M3.500 1.500h7l4 4v11h-11z" fill="#fff" stroke="#666"/><path d="M10.500 1.500v4h4" fill="#e6e6e6" stroke="#666"/>`),
  undo: svg(arrow),
  redo: svg(`<g transform="matrix(-1 0 0 1 18 0)">${arrow}</g>`),
  find: svg(`<circle cx="7.500" cy="7.500" r="4.700" fill="#eaf3fb" stroke="#555" stroke-width="1.700"/><path d="m11 11 5 5" stroke="#555" stroke-width="2.400"/>`),
};
