import {mkdirSync,readdirSync,readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
let N=0;const CAP=1500;let AB=0,PB=0;const PCAP=3000;
const PR=[],SU=[],CT=[];
for(let b=0;b<72;b++){PR.push(new Uint8Array(73));SU.push(new Uint8Array(73));CT.push(new Int32Array(73));}
const FP=new Int16Array(73),EP=new Int16Array(73),CF=new Uint8Array(72),CE=new Uint8Array(72);
function line(a,k,ch){
 const n=a.length,m=k.length;
 for(let j=0;j<n;j++){FP[j+1]=FP[j]+(a[j]==2?1:0);EP[j+1]=EP[j]+(a[j]==1?1:0);}
 for(let p=0;p<=n;p++)PR[0][p]=EP[p]==0?1:0;
 for(let p=n;p>=0;p--)SU[0][p]=EP[n]-EP[p]==0?1:0;
 for(let b=1;b<=m;b++){
  const c=k[b-1];
  for(let p=0;p<=n;p++){
   let v=p>0&&a[p-1]!=1&&PR[b][p-1];
   if(p>=c){const s=p-c;
    if(FP[p]-FP[s]==0&&(s==0?b==1:a[s-1]!=1&&PR[b-1][s-1]))v=1;}
   PR[b][p]=v?1:0;
  }
  const d=k[m-b];
  for(let p=n;p>=0;p--){
   let v=p<n&&a[p]!=1&&SU[b][p+1];
   if(p+d<=n){const e=p+d;
    if(FP[e]-FP[p]==0&&(e==n?b==1:a[e]!=1&&SU[b-1][e+1]))v=1;}
   SU[b][p]=v?1:0;
  }
 }
 CF.fill(0,0,n);CE.fill(0,0,n);
 for(let b=0;b<m;b++){
  const c=k[b];
  for(let s=0;s+c<=n;s++){
   if(FP[s+c]-FP[s])continue;
   if(s>0){if(a[s-1]==1||!PR[b][s-1])continue;}else if(b)continue;
   const e=s+c;
   if(e<n){if(a[e]==1||!SU[m-b-1][e+1])continue;}else if(b!=m-1)continue;
   for(let t=s;t<e;t++)CF[t]=1;
  }
 }
 for(let j=0;j<n;j++)if(a[j]!=1)for(let b=0;b<=m;b++)if(PR[b][j]&&SU[m-b][j+1]){CE[j]=1;break;}
 let r=0;
 for(let j=0;j<n;j++){
  if(a[j])continue;
  if(!CF[j]&&!CE[j])return -1;
  if(CF[j]&&!CE[j]){a[j]=1;r=1;ch.push(j);}
  else if(CE[j]&&!CF[j]){a[j]=2;r=1;ch.push(j);}
 }
 return r;
}
function prop(g,W,H,rs,cs,sd){
 const q=[],iq=new Uint8Array(H+W),rw=new Array(W),cw=new Array(H);
 if(sd)for(const L of sd){q.push(L);iq[L]=1;}
 else{for(let y=0;y<H;y++){q.push(y);iq[y]=1;}for(let x=0;x<W;x++){q.push(H+x);iq[H+x]=1;}}
 let h=0;
 while(h<q.length){
  const L=q[h++];iq[L]=0;const ch=[];
  if(L<H){
   const y=L;
   for(let x=0;x<W;x++)rw[x]=g[y*W+x];
   const r=line(rw,rs[y],ch);
   if(r<0)return -1;
   if(r>0){for(const j of ch){g[y*W+j]=rw[j];if(!iq[H+j]){q.push(H+j);iq[H+j]=1;}}}
  }else{
   const x=L-H;
   for(let y=0;y<H;y++)cw[y]=g[y*W+x];
   const r=line(cw,cs[x],ch);
   if(r<0)return -1;
   if(r>0){for(const j of ch){g[j*W+x]=cw[j];if(!iq[j]){q.push(j);iq[j]=1;}}}
  }
 }
 return 0;
}
function unk(g){for(let i=0;i<g.length;i++)if(!g[i])return 1;return 0;}
function probe(g,W,H,rs,cs){
 for(;;){
  let forced=0;
  for(let i=0;i<g.length&&!forced;i++){
   if(g[i])continue;
   const y=(i/W)|0,x=i%W;
   for(const v of[1,2]){
    if(++PB>PCAP)return null;
    const t=g.slice();t[i]=v;
    if(prop(t,W,H,rs,cs,[y,H+x])<0){g[i]=3-v;forced=1;break;}
    if(!unk(t))return t;
   }
  }
  if(forced){
   if(prop(g,W,H,rs,cs)<0)return null;
   if(!unk(g))return g;
   continue;
  }
  return null;
 }
}
function cntP(a,k){
 const n=a.length,m=k.length;
 for(let j=0;j<n;j++){FP[j+1]=FP[j]+(a[j]==2?1:0);EP[j+1]=EP[j]+(a[j]==1?1:0);}
 for(let p=0;p<=n;p++)CT[0][p]=EP[p]==0?1:0;
 for(let b=1;b<=m;b++){
  const c=k[b-1];
  for(let p=0;p<=n;p++){
   let v=p>0&&a[p-1]!=1?CT[b][p-1]:0;
   if(p>=c){const s=p-c;
    if(FP[p]-FP[s]==0){
     if(s==0){if(b==1)v+=1;}
     else if(a[s-1]!=1)v+=CT[b-1][s-1];
    }}
   CT[b][p]=v>999?999:v;
  }
 }
 return CT[m][n];
}
function enumP(a,k){
 const n=a.length,m=k.length,out=[],pl=new Array(n).fill(2);
 (function rec(b,pos){
  if(b==m){if(pos>=n||EP[n]-EP[pos]==0){if(out.length<64)out.push(pl.slice());}return;}
  const c=k[b];
  for(let s=pos;s+c<=n;s++){
   if(EP[s]-EP[pos])break;
   if(FP[s+c]-FP[s])continue;
   if(s+c<n&&a[s+c]==1)continue;
   for(let t=s;t<s+c;t++)pl[t]=1;
   rec(b+1,s+c+1);
   for(let t=s;t<s+c;t++)pl[t]=2;
   if(out.length>64)return;
  }
 })(0,0);
 return out;
}
function colA(g,W,H,x){const a=new Array(H);for(let y=0;y<H;y++)a[y]=g[y*W+x];return a;}
function dfs(g,W,H,rs,cs){
 if(++N>CAP){AB=1;return null;}
 const ru=new Array(H).fill(0),cu=new Array(W).fill(0);
 for(let y=0;y<H;y++)for(let x=0;x<W;x++)if(!g[y*W+x]){ru[y]++;cu[x]++;}
 let tot=0;for(let y=0;y<H;y++)tot+=ru[y];
 if(!tot)return g;
 const cd=[];
 for(let y=0;y<H;y++)if(ru[y])cd.push([ru[y],1,y]);
 for(let x=0;x<W;x++)if(cu[x])cd.push([cu[x],0,x]);
 cd.sort((a,b)=>a[0]-b[0]);
 let bi=-1,bc=999;
 for(let i=0;i<Math.min(4,cd.length);i++){
  const[,r,ix]=cd[i];
  const a=r?g.slice(ix*W,ix*W+W):colA(g,W,H,ix);
  const c=cntP(a,r?rs[ix]:cs[ix]);
  if(c<bc){bc=c;bi=i;}
  if(bc<=2)break;
 }
 if(bc<=64){
  const[,r,ix]=cd[bi];
  const a=r?g.slice(ix*W,ix*W+W):colA(g,W,H,ix);
  const k=r?rs[ix]:cs[ix];
  cntP(a,k);
  const pls=enumP(a,k);
  for(const pl of pls){
   const t=g.slice();
   if(r)for(let x=0;x<W;x++)t[ix*W+x]=pl[x];
   else for(let y=0;y<H;y++)t[y*W+ix]=pl[y];
   if(prop(t,W,H,rs,cs,[r?ix:H+ix])<0)continue;
   const s=dfs(t,W,H,rs,cs);
   if(s)return s;
   if(AB)return null;
  }
  return null;
 }
 let cell=-1,bs=1e9;
 for(let y=0;y<H;y++)for(let x=0;x<W;x++)if(!g[y*W+x]&&ru[y]+cu[x]<bs){bs=ru[y]+cu[x];cell=y*W+x;}
 const y=(cell/W)|0,x=cell%W;
 for(const v of[1,2]){
  const t=g.slice();t[cell]=v;
  if(prop(t,W,H,rs,cs,[y,H+x])<0)continue;
  const s=dfs(t,W,H,rs,cs);
  if(s)return s;
  if(AB)return null;
 }
 return null;
}
const ps=[];
for(const id of readdirSync(I).sort()){
 const t=readFileSync(join(I,id,'puzzle.txt'),'utf8').trim().split('\n');
 const W=+t[0].split(' ')[0],H=+t[0].split(' ')[1];
 const cl=l=>l.trim()=='0'?[]:l.trim().split(' ').map(Number);
 ps.push({id,W,H,rs:t.slice(1,1+H).map(cl),cs:t.slice(1+H,1+H+W).map(cl)});
}
ps.sort((a,b)=>a.W*a.H-b.W*b.H||(a.id<b.id?-1:1));
for(const p of ps){
 const g=new Int8Array(p.W*p.H);
 N=0;PB=0;AB=0;
 let s=null;
 if(prop(g,p.W,p.H,p.rs,p.cs)<0)s=null;
 else if(!unk(g))s=g;
 else{
  let u=0;for(let i=0;i<g.length;i++)if(!g[i])u++;
  if(!(g.length>=1000&&u*50>=49*g.length)){
   s=probe(g,p.W,p.H,p.rs,p.cs);
   if(!s&&N<CAP){AB=0;s=dfs(g,p.W,p.H,p.rs,p.cs);}
  }
 }
 const f=s||g,out=[];
 for(let y=0;y<p.H;y++){let r='';for(let x=0;x<p.W;x++)r+=f[y*p.W+x]==1?'#':'.';out.push(r);}
 mkdirSync(join(O,p.id),{recursive:true});
 writeFileSync(join(O,p.id,'solution.txt'),out.join('\n')+'\n');
}
