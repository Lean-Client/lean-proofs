// Server-only PNG renderer. Only the local glyph masks and brand mark are used.
// Text never becomes HTML, SVG, a file name, or a network request.
import {readFileSync} from "node:fs";
import {crc32,deflateSync,inflateSync} from "node:zlib";

const art=JSON.parse(readFileSync(new URL("./cardArt.json",import.meta.url),"utf8"));
const masks=new Map();
const W=1200,H=630,stride=W*3+1;
const uint=n=>{const b=Buffer.alloc(4);b.writeUInt32BE(n);return b};
function chunk(name,bytes) {
  const data=Buffer.concat([Buffer.from(name),bytes]);
  return Buffer.concat([uint(bytes.length),data,uint(crc32(data))]);
}
function png(pixels) {
  const header=Buffer.concat([uint(W),uint(H),Buffer.from([8,2,0,0,0])]);
  return Buffer.concat([Buffer.from("89504e470d0a1a0a","hex"),chunk("IHDR",header),
    chunk("IDAT",deflateSync(pixels,{level:4})),chunk("IEND",Buffer.alloc(0))]);
}
const blue=[33,68,246],sky=[224,232,255],ink=[15,24,57],muted=[74,87,121],white=[255,255,255];
const normalize=s=>s.normalize("NFKD").replace(/\p{Mark}/gu,"").replace(/[–—]/g,"-")
  .replace(/[‘’]/g,"'").replace(/[“”]/g,'"').replace(/[^ -~·…]/gu," ").replace(/\s+/g," ").trim();
const advance=(ch,size)=>size*(art[ch][0]/72-0.038);
const width=(str,size)=>[...str].reduce((n,ch)=>n+advance(ch,size),0);
function wrap(str,size,limit){
  const lines=[];
  let line="";
  for(const ch of str) {
    if(width(line+ch,size)>limit){
      const i=line.lastIndexOf(" ");
      if(i<1 || ch===" "){ lines.push(line);line=""; }
      else { lines.push(line.slice(0,i));line=line.slice(i+1); }
    }
    if (line || ch!==" ") line+=ch;
  }
  if(line) lines.push(line);
  return lines;
}
export function bountyImage({title,badge,amount,network,short}) {
  const data=Buffer.alloc(H*stride);
  function rect(x,y,w,h,color){
    for(let r=y;r<y+h;r++)data.fill(Buffer.from(color),r*stride+1+3*x,r*stride+1+3*(x+w));
  }
  function stamp(ch,x,y,scale,color) {
    if (!masks.has(ch)) masks.set(ch,inflateSync(Buffer.from(art[ch][1],"base64")));
    const mask=masks.get(ch);
    for (let j=0;j<112*scale;j++) {
      const row=Math.floor((j+0.5)/scale);
      if (row>111||j+y<0||j+y>=H) continue;
      for (let i=0;i<112*scale;i++){
        if(i+x<0 || i+x>=W) continue;
        const col=Math.floor((i+0.5)/scale);
        if (col>111) continue;
        const a=mask[row*112+col];
        if(!a)continue;
        const p=(j+y)*stride+1+(i+x)*3;
        for(let k=0;k<3;k++)data[p+k]=(color[k]*a+data[p+k]*(255-a))/255;
      }
    }
  }
  function text(value,x,y,size,color) {
    for(const ch of value){
      stamp(ch,Math.round(x-6*size/72),Math.round(y-81*size/72),size/72,color);
      x+=advance(ch,size);
    }
  }
  rect(0,0,W,H,[248,250,255]);
  rect(0,0,15,H,blue);
  for(let r=0;r<18;r++)for(let c=0;c<18;c++){
    const tone=248-Math.round(32*Math.max(0,(c-r)/17));
    rect(710+28*c,12+r*27,5,5,[tone,tone+2,255]);
  }
  rect(73,57,70,70,blue);stamp("logo",73,57,70/112,white);
  text("Lean Client",162,105,39,ink);
  const mark=network.toUpperCase()+"   /   "+badge.toUpperCase();
  const size=Math.min(25,534/width(mark,1));
  text(mark,1123-width(mark,size),103,size,blue);
  text("PROOF BOUNTY",73,210,24,muted);
  const headline=normalize(title)||"Solana program proof";
  let fs=72, lines=wrap(headline,fs,1050);
  while (lines.length>3 && fs>46) {fs-=2;lines=wrap(headline,fs,1050)}
  if(lines.length>3) lines[2]=lines[2].slice(0,-2).trimEnd()+"…";
  lines.slice(0,3).forEach((s,i)=>text(s,70,290+i*(fs+6),fs,ink));
  rect(0,489,W,H-489,blue);
  text(amount||"View bounty",72,580,Math.min(55,630/width(amount||"View bounty",1)),white);
  const id="Vault   "+short;
  text(id,1123-width(id,28),573,28,sky);
  return png(data);
}
