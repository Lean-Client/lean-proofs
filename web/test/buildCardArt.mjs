// Rebuild the compact mask file with Chromium on a host with DejaVu Sans Bold.
// No web fonts, browser or native image library are needed at request time.
import {readFile,writeFile} from "node:fs/promises";
import {deflateSync} from "node:zlib";
const {chromium}=await import(process.env.PLAYWRIGHT_CORE||"playwright-core");
const browser=await chromium.launch({args:["--disable-gpu"]});
try {
  const page=await browser.newPage();
  const logo=await readFile(new URL("../logo.svg",import.meta.url),"utf8");
  const data=await page.evaluate(async svg=>{
    const canvas=document.createElement("canvas");canvas.width=canvas.height=112;
    const ctx=canvas.getContext("2d",{willReadFrequently:true});
    ctx.font='bold 72px "DejaVu Sans"';
    const alpha=()=>btoa(String.fromCharCode(...ctx.getImageData(0,0,112,112).data.filter((_,i)=>i%4===3)));
    const chars=[...Array.from({length:95},(_,i)=>String.fromCharCode(32+i)),"·","…"];
    const glyphs=chars.map(c=>{
      ctx.clearRect(0,0,112,112);ctx.fillText(c,6,81);
      return [c,ctx.measureText(c).width,alpha()];
    });
    const image=new Image();image.src="data:image/svg+xml;base64,"+btoa(svg.replace(/<rect[^>]+\/>/,""));
    await image.decode();ctx.clearRect(0,0,112,112);ctx.drawImage(image,0,0,112,112);
    glyphs.push(["logo",112,alpha()]);
    return glyphs;
  },logo);
  const packed=Object.fromEntries(data.map(([c,w,b])=>[c,[w,deflateSync(Buffer.from(b,"base64"),{level:9}).toString("base64")]]));
  await writeFile(new URL("../src/cardArt.json",import.meta.url),JSON.stringify(packed,null,2)+"\n");
} finally {await browser.close()}
