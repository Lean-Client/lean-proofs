// All geometry is local. The mint picks a landscape, independent of sale terms.
// Keep the focal point near the middle so narrow crops still tell the story.
const ink = (color, d) => `<path fill="#${color}" d="${d}"/>`;
const at = (x, y, art) => `<g transform="translate(${x} ${y})">${art}</g>`;
const repeat = (art, points) => points.map(([x, y]) => at(x, y, art)).join("");
const bank = (color, d) => ink(color, "M0 " + d + "H300V52H0Z");
const sky = (colors, art) => `<svg aria-hidden="true" focusable="false" viewBox="0 0 300 52" preserveAspectRatio="xMidYMid slice" shape-rendering="crispEdges" style="background:linear-gradient(${colors})">${art}</svg>`;
const clouds = (light, shadow, positions) => repeat(
  ink(light, "M0 8h6V6h4V4h3V2h4V0h8v2h4v3h6v2h5v2h7v2H0zM52 10h6v1h-6z") +
  ink(shadow, "M5 10h7V8h6V6h6V4h4v2h3v2h5v2h5v1H5zM15 13h13v1H15z"), positions);
const sun = (x, y, light, shade) => at(x, y,
  ink(light, "M-5 0H5v1h3v2h2v3h2v3h1v8h-1v3h-2v3H8v2H5v1H-5v-1h-3v-2h-2v-3h-2v-3h-1V9h1V6h2V3h2V1h3z") +
  ink(shade, "M-13 14H0v-2H9V9h3v10h-2v3H8v2H5v2H-5v-1h-3v-2h-2v-3h-2v-3h-1z"));
const gulls = repeat(ink("ffffff", "M0 0h3v1h1v1h1V1h1V0h3v1H7v1H6v1H3V2H2V1H0z"), [[0,4],[12,0],[18,7]]);
const grove = (dark, bright, points) => repeat(
  ink(dark, "M3 0h1v3h1v3h1v3h1v3H4v3H3v-3H0V9h1V6h1V3h1z") +
  ink(bright, "M3 0h1v7H3v2H1V6h1V3h1z"), points);
const waves = ink("fff6df", "M-10 0H9v1H-10zM-6 2H5v1H-6zM-8 4H1v1H-8zM4 4h9v1H4zM-4 7h10v1H-4zM-18 9h15v1h-15zM2 10h10v1H2zM-8 13H2v1H-8zM-12 16H6v1H-12z");
const ripples = repeat(ink("ffffff", "M0 0h6v1H0zM9 0h3v1H9zM20 3h9v1h-9z"), [[49,37],[72,45],[189,38],[151,46],[216,45]]);
const peaks = "25h20V23h9V21h7V19h6V17h5v2h4v3h6v3h7v2h10v-3h9v-3h7v-3h4v-2h4v-3h4v2h4v3h5v2h3v2h5v3h4v2h8v2h11v2h22v-2h9v-3h10v-2h7v-3h5v-2h4v-3h6v2h5v3h4v3h5v2h6v2h10V25h9v-3h8v-3h5v-3h7v-3h5v3h4v2h4v3h6v2h6v3";
const snow = "M83 21h7v-3h4v-2h4v-3h4v2h4v3h5v2h3v2h5v2h-8v-2h-6v-3h-4v2h-4v-2h-4v3H83zM182 24h7v-3h5v-2h4v-3h6v2h5v3h4v3h-7v-2h-5v-2h-3v2h-4v2z";
const ridge = "25h13v3h14v2h14v-3h8v-2h9v2h8v2h10v3h18v-2h8v-2h7v2h11v2h11v2h37v-2h13v-2h9v-2h12v-2h8v-2h6v2h9v3h12v2h16v-2h9v-2h15v-3h11";

// A sunlit alpine meadow.
const alpine = sky("#3381ff,#68cfff 44%,#fffad1 77%",
  sun(153,6,"fffac9","ffda66") +
  clouds("ffffff","c2e6ff",[[18,6],[75,1],[159,11],[218,3]]) +
  at(112,7,gulls) + bank("80baff",peaks) + ink("f6faff",snow) +
  bank("4086de",ridge) +
  bank("205cc4","31h24V28h14V23h8v2h6v3h7v3h8v2h8v3h6v2h14v2h45v-2h16v-2h16v-3h8v-3h10v-2h20v2h14v2h14v2h23v-2h13v-2") +
  bank("c8f86d","35h35v2h50v3h37v-2h29v-2h21v-2h23v-2h23v2h27v2h20v3") +
  bank("66d05c","38h38v2h56v3h33v-2h29v-2h18v-2h24v-2h22v2h27v2h24v2") +
  bank("17ab72","31h36v2h16v2h25v2h16v2h10v2h11v2h15v2h12v2h15v2h11v2h43V31h49v-3h11v-2h9v-3h10v-2") +
  grove("11876b","52ca64",[[52,22],[69,26],[79,24],[91,30],[215,21],[223,18],[205,25]]) +
  bank("087e70","40h45v2h37v2h17v2h19v3h12v2h13v1h19V49h16v-2h15v-3h15v-3h12v-3h17v-3h17v-3h14v-2h10v-2h8v-2h6v-2") +
  grove("115266","109373",[[22,29],[28,32],[47,34],[61,33],[211,33],[224,28],[232,24],[239,27],[248,22],[254,26],[267,22]]) +
  bank("0c635c","45h19v-2h17v2h22v2h16v2h13v2h18v1h98V50h17v-2h13v-2h24v-2h16v-2h11v-3") +
  repeat(ink("21ae85","M0 0h6v1H0zM9 2h3v1H9zM15 0h7v1h-7z"),[[77,45],[109,49],[202,46],[258,40]]) +
  repeat(ink("fff6b0","M0 0h2v2H0zM6 3h1v1H6zM11 1h2v1h-2z"),[[81,42],[117,46],[158,42],[180,40],[194,37]]));

// An evening sail across the lake.
const sunset = sky("#8664ea,#fe90ad 41%,#ffd389 66%,#fff0ca",
  clouds("ffced7","fda8c0",[[24,9],[91,3],[187,6],[245,2]]) +
  sun(141,10,"fffcd3","ffe394") +
  ink("ffc894","M75 24h58v1H75zM130 28h41v1h-41zM150 20h25v1h-25z") +
  at(162,9,gulls) + bank("ba79c8",peaks) + ink("ffa7b0",snow) +
  bank("8054b9",ridge) +
  bank("ffb18d","35") + bank("ff84a6","38") + bank("b068dc","45") + bank("8050ce","50") +
  at(141,35,waves) + ripples +
  at(172,29,ink("fff6da","M6 0h1v10H0V8h2V6h1V4h2V2h1zM8 4h1v2h1v2h2v2H8z") +
    ink("452778","M-1 10h15v1h-2v1H1v-1h-2zM4 13h6v1H4z")) +
  bank("5f409e","26h31v2h16v2h11v2h13v2h12v2h8v2h11v2h11v12h85V41h9v-2h14v-3h8v-2h9v-2h14v-2h9v-2") +
  grove("43267f","553795",[[67,22],[74,26],[84,25],[227,22],[238,19],[243,22]]) +
  bank("382169","32h45v2h13v3h15v2h19v3h11v3h12v3h14v4h53V50h9v-2h11v-2h16v-3h11v-3h16v-3h12v-3h16v-2h8v-2h13v-3h7v-2") +
  grove("281751","39206a",[[38,23],[44,28],[52,22],[60,29],[208,36],[221,35],[229,28],[247,24],[264,19],[271,24],[284,16]]) +
  bank("281751","36h22v2h18v3h19v2h25v3h10v3h13v2h12v1h94V49h17v-3h20v-3h17v-4h13v-3h11v-3"));

// A little lighthouse at the inlet.
const coast = sky("#007fdf,#39cae1 47%,#b1fff5 69%",
  clouds("fcffea","91ebef",[[2,5],[81,6],[178,3],[226,6]]) +
  at(128,9,gulls) + bank("53bdd0",ridge) +
  bank("36e4d7","35") + bank("1bc1d1","39") + bank("078adb","46") + ripples +
  at(128,33,waves) +
  bank("204697","25h31v2h8v2h22v4h9v6h4v5h10v3h9v5h54V46h6v-6h7v-7h5v-4h33v3h9v4h11v3h7v4h8v3h10V39h8v-5h7v-5h10v-3h12v-6h11v-2") +
  ink("123669","M0 37h17v-5h29v2h10v5h6v5h3v4h11v4H0zM167 52V42h5v-6h5v11h6v-7h5v-8h12v6h6v4h8v6h7v4zM255 52V39h8v-6h17v-8h20v27z") +
  ink("00a178","M0 23h28v2h14v2h21v4h6v3H41v-4H0zM152 40h6V32h7v-4h13v-3h15v3h9v2h7v4h10v5h-18v-3h-21v-3h-12v2h-7v5zM246 37h5v-5h7v-5h10v-4h12v-6h20v8h-12v4h-19v5h-9v4z") +
  ink("7bdc55","M47 26h16v4h6v1H61v-3H47zM158 32h7v-4h12v-3h16v2h-13v3h-12v3h-10zM201 32h7v1h-7zM255 32h5v-5h12v2h-10v5h-7z") +
  grove("09646a","18b88a",[[37,11],[48,14],[56,18],[182,12],[189,16],[199,17],[205,21],[263,15],[270,9]]) +
  at(166,1,ink("143a79","M4 0h2v3h2v2h2v2H9v5h2v2H9v8h1v7H0v-7h1v-8h-2v-2h2V7H0V5h2V3h2z") +
    ink("fffdeb","M2 14h6v5H2zM1 23h8v5H1z") + ink("ff6c52","M2 19h6v4H2zM2 5h6v1H2z") +
    ink("ffc94e","M2 8h6v4H2z") + ink("ffffcb","M3 8h3v3H3z")) +
  ink("75fff2","M48 40h20v1H48zM71 46h11v1H71zM149 44h14v1h-14zM165 41h7v1h-7zM189 49h22v1h-22zM217 44h10v1h-10zM228 47h17v1h-17z"));

// Moonlit city lights.
const tower = ink("1a2366","M0 30V5h3V2h2V0h1v2h2v3h2v25zM11 30V13h7v17z") +
  ink("4247a8","M0 5h3v25H0zM11 13h2v17h-2z") +
  ink("ffca87","M3 7h1v2H3zM6 7h1v2H6zM3 11h1v2H3zM6 15h1v2H6zM3 19h1v2H3zM14 15h2v1h-2zM14 19h2v1h-2z");
const midnight = sky("#161456,#4843ce 40%,#ee87d7 78%",
  repeat(ink("fffcdf","M0 1h3v1H0zM1 0h1v3H1zM12 3h1v1h-1zM20 9h1v1h-1zM26 2h1v1h-1z"),[[27,10],[70,4],[99,15],[138,6],[176,9],[218,3],[262,12]]) +
  ink("fff7c7","M140 5h4v2h-3v3h-2v7h3v2h7v-2h2v4h-3v2h-10v-2h-3v-3h-2v-8h2V7h5z") +
  ink("b3eaff","M162 20h4v-2h4v-2h4v-2h4v-2h4v1h-3v2h-4v2h-4v2h-4v2h-5z") +
  bank("8057d5",ridge) +
  repeat(tower,[[10,10],[28,20],[46,17],[64,9],[82,19],[100,24],[118,32],[183,23],[201,13],[219,9],[237,17],[255,18],[273,23],[291,21]]) +
  bank("0e1447","29h29V23h6v11h11v-4h14v8h10v-5h9v4h12v5h20v-4h6v6h19v3h29v-4h7v-5h9v4h17v-7h19v-6h8v5h11v5h11V26h13v5") +
  repeat(ink("779ffe","M0 0h2v2H0zM4 0h2v2H4zM0 4h2v2H0zM9 4h2v2H9zM14 10h3v1h-3z"),[[35,37],[59,41],[87,42],[109,45],[181,44],[209,38],[241,42],[254,34]]));

const scenes = [coast, alpine, midnight, sunset];
export function launchPanorama(mint) {
  const prefix = String(mint);
  return scenes[((prefix.charCodeAt(0) + prefix.charCodeAt(1)) >>> 0) % scenes.length];
}
