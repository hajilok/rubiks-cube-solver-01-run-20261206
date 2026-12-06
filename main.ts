import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';

const F='URFDLB',
BCP=[[3,0,1,2,4,5,6,7],[4,1,2,0,7,5,6,3],[1,5,2,3,0,4,6,7],[0,1,2,3,5,6,7,4],[0,2,6,3,4,1,5,7],[0,1,3,7,4,5,2,6]],
BCO=[[0,0,0,0,0,0,0,0],[2,0,0,1,1,0,0,2],[1,2,0,0,2,1,0,0],[0,0,0,0,0,0,0,0],[0,1,2,0,0,2,1,0],[0,0,1,2,0,0,2,1]],
BEP=[[3,0,1,2,4,5,6,7,8,9,10,11],[8,1,2,3,11,5,6,7,4,9,10,0],[0,9,2,3,4,8,6,7,1,5,10,11],[0,1,2,3,5,6,7,4,8,9,10,11],[0,1,10,3,4,5,9,7,8,2,6,11],[0,1,2,11,4,5,6,10,8,9,3,7]],
BEO=[[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,1,0,0,1,1]],
ff=(f,n)=>9*F.indexOf(f)+n-1,
CF=[[ff('U',9),ff('R',1),ff('F',3)],[ff('U',7),ff('F',1),ff('L',3)],[ff('U',1),ff('L',1),ff('B',3)],[ff('U',3),ff('B',1),ff('R',3)],[ff('D',3),ff('F',9),ff('R',7)],[ff('D',1),ff('L',9),ff('F',7)],[ff('D',7),ff('B',9),ff('L',7)],[ff('D',9),ff('R',9),ff('B',7)]],
EF=[[ff('U',6),ff('R',2)],[ff('U',8),ff('F',2)],[ff('U',4),ff('L',2)],[ff('U',2),ff('B',2)],[ff('D',6),ff('R',8)],[ff('D',2),ff('F',8)],[ff('D',4),ff('L',8)],[ff('D',8),ff('B',8)],[ff('F',6),ff('R',4)],[ff('F',4),ff('L',6)],[ff('B',6),ff('L',4)],[ff('B',4),ff('R',6)]],
CC=['URF','UFL','ULB','UBR','DFR','DLF','DBL','DRB'],
EC=['UR','UF','UL','UB','DR','DF','DL','DB','FR','FL','BL','BR'],
MN=[];for(let f=0;f<6;f++)for(const s of['','2',"'"])MN.push(F[f]+s);

const mk=(cp,co,ep,eo)=>({cp:Uint8Array.from(cp??[0,1,2,3,4,5,6,7]),co:Uint8Array.from(co??[0,0,0,0,0,0,0,0]),ep:Uint8Array.from(ep??[0,1,2,3,4,5,6,7,8,9,10,11]),eo:Uint8Array.from(eo??[0,0,0,0,0,0,0,0,0,0,0,0])});
function mulI(d,a,b){
  const ac=a.cp,ao=a.co,ae=a.ep,af=a.eo,bc=b.cp,bo=b.co,be=b.ep,bf=b.eo,dc=d.cp,do_=d.co,de=d.ep,df=d.eo;
  for(let i=0;i<8;i++){const x=bc[i];dc[i]=ac[x];const oa=ao[x],ob=bo[i],ma=oa>=3?1:0,mb=ob>=3?1:0,va=oa>=3?oa-3:oa,vb=ob>=3?ob-3:ob;let v=mb?3-va+vb:va+vb;if(v>=3)v-=3;do_[i]=v+((ma^mb)?3:0);}
  for(let i=0;i<12;i++){const x=be[i];de[i]=ae[x];df[i]=af[x]^bf[i];}
  return d;
}
const mul=(a,b)=>mulI(mk(),a,b);
function invC(a){const cp=new Uint8Array(8),co=new Uint8Array(8),ep=new Uint8Array(12),eo=new Uint8Array(12);for(let i=0;i<8;i++)cp[a.cp[i]]=i;for(let i=0;i<8;i++){const oa=a.co[cp[i]],m=oa>=3?1:0,v=oa%3;co[i]=m?v+3:(3-v)%3;}for(let i=0;i<12;i++)ep[a.ep[i]]=i;for(let i=0;i<12;i++)eo[i]=a.eo[ep[i]];return{cp,co,ep,eo};}
const eqC=(a,b)=>{for(let i=0;i<8;i++)if(a.cp[i]!==b.cp[i]||a.co[i]!==b.co[i])return false;for(let i=0;i<12;i++)if(a.ep[i]!==b.ep[i]||a.eo[i]!==b.eo[i])return false;return true;};
const isSolved=c=>{for(let i=0;i<8;i++)if(c.cp[i]!==i||c.co[i]!==0)return false;for(let i=0;i<12;i++)if(c.ep[i]!==i||c.eo[i]!==0)return false;return true;};
function fromF(s){const c=mk();for(let i=0;i<8;i++){let o=0;while(s[CF[i][o]]!=='U'&&s[CF[i][o]]!=='D')o++;const c0=s[CF[i][o]],c1=s[CF[i][(o+1)%3]],c2=s[CF[i][(o+2)%3]];c.cp[i]=CC.findIndex(x=>x[0]===c0&&x[1]===c1&&x[2]===c2);c.co[i]=o;}for(let i=0;i<12;i++){const a=s[EF[i][0]],b=s[EF[i][1]];let j=EC.findIndex(x=>x[0]===a&&x[1]===b),o=0;if(j<0){j=EC.findIndex(x=>x[0]===b&&x[1]===a);o=1;}c.ep[i]=j;c.eo[i]=o;}return c;}
function symMap(m){const cp=new Uint8Array(8),co=new Uint8Array(8),ep=new Uint8Array(12),eo=new Uint8Array(12);for(let f=0;f<8;f++){const im=[...CC[f]].map(h=>m[h]);for(let j=0;j<8;j++){const t=CC[j],i0=t.indexOf(im[0]);if(i0<0)continue;if(t[(i0+1)%3]===im[1]&&t[(i0+2)%3]===im[2]){cp[j]=f;co[j]=i0;break;}if(t[(i0+2)%3]===im[1]&&t[(i0+1)%3]===im[2]){cp[j]=f;co[j]=i0+3;break;}}}for(let f=0;f<12;f++){const im=[...EC[f]].map(h=>m[h]);for(let j=0;j<12;j++){const t=EC[j];if(t[0]===im[0]&&t[1]===im[1]){ep[j]=f;eo[j]=0;break;}if(t[0]===im[1]&&t[1]===im[0]){ep[j]=f;eo[j]=1;break;}}}return{cp,co,ep,eo};}

const MV=[];for(let f=0;f<6;f++){const b=mk(BCP[f],BCO[f],BEP[f],BEO[f]);let c=mk();for(let p=0;p<3;p++){c=mul(c,b);MV.push(c);}}
const IMV=new Uint8Array(18);for(let f=0;f<6;f++)for(let p=0;p<3;p++)IMV[f*3+p]=f*3+(2-p);
const sU3=symMap({U:'R',R:'F',F:'U',D:'L',L:'B',B:'D'}),sU32=mul(sU3,sU3),sF2=symMap({U:'D',D:'U',R:'L',L:'R',F:'F',B:'B'}),sU4=symMap({U:'U',D:'D',F:'L',L:'B',B:'R',R:'F'}),sLR=symMap({U:'U',D:'D',F:'F',B:'B',R:'L',L:'R'});
const AX=[mk(),sU3,sU32],AXI=[mk(),sU32,sU3],SYM=[];{let x=mk();for(let i=0;i<16;i++){SYM.push(x);x=mul(x,sLR);if(i%2===1)x=mul(x,sU4);if(i%8===7)x=mul(x,sF2);}}
const sInv=new Uint8Array(16),sMul=new Uint8Array(256),sMv=new Uint8Array(288),axIM=new Uint8Array(54);
for(let i=0;i<16;i++)for(let j=0;j<16;j++){const k=SYM.findIndex(s=>eqC(s,mul(SYM[i],SYM[j])));sMul[i*16+j]=k;if(k===0)sInv[i]=j;}
for(let s=0;s<16;s++)for(let m=0;m<18;m++)sMv[s*18+m]=MV.findIndex(x=>eqC(x,mul(mul(SYM[s],MV[m]),SYM[sInv[s]])));
for(let a=0;a<3;a++)for(let m=0;m<18;m++)axIM[a*18+m]=MV.findIndex(x=>eqC(x,mul(mul(AXI[a],MV[m]),AX[a])));
const UD=[0,1,2,4,7,9,10,11,13,16],S2U=new Int8Array(18).fill(-1);for(let i=0;i<10;i++)S2U[UD[i]]=i;
const sMvU=new Uint8Array(160);for(let s=0;s<16;s++)for(let m=0;m<10;m++)sMvU[s*10+m]=S2U[sMv[s*18+UD[m]]];
const Cnk=Array.from({length:13},()=>new Int32Array(13));for(let n=0;n<=12;n++){Cnk[n][0]=1;for(let k=1;k<=n;k++)Cnk[n][k]=Cnk[n-1][k-1]+Cnk[n-1][k];}
const FA=[1,1,2,6,24,120,720,5040,40320];

const gTw=c=>{let v=0;for(let i=0;i<7;i++)v=v*3+c.co[i];return v;};
const sTw=(c,v)=>{let p=0;for(let i=6;i>=0;i--){c.co[i]=v%3;p+=c.co[i];v=(v/3)|0;}c.co[7]=(3-p%3)%3;};
const gFl=c=>{let v=0;for(let i=0;i<11;i++)v=(v<<1)|c.eo[i];return v;};
const sFl=(c,v)=>{let p=0;for(let i=10;i>=0;i--){c.eo[i]=v&1;p^=v&1;v>>=1;}c.eo[11]=p;};
const gSl=c=>{let a=0,x=0;for(let j=11;j>=0;j--)if(c.ep[j]>=8)a+=Cnk[11-j][++x];return a;};
const sSl=(c,a)=>{let x=4,o=0,s=8;for(let j=0;j<12;j++){const cn=Cnk[11-j][x];if(a>=cn){c.ep[j]=s++;a-=cn;x--;}else c.ep[j]=o++;}};
function gP(r,n){let v=0;for(let i=0;i<n-1;i++){let c=0;for(let j=i+1;j<n;j++)if(r[j]<r[i])c++;v=v*(n-i)+c;}return v;}
function sP(r,n,v,o=0){const a=[];for(let i=0;i<n;i++)a.push(i+o);for(let i=0;i<n;i++){const f=FA[n-1-i],k=(v/f)|0;v%=f;r[i]=a.splice(k,1)[0];}}
const gCP=c=>gP(c.cp,8),sCP=(c,v)=>sP(c.cp,8,v),gEP=c=>gP(c.ep,8),sEP=(c,v)=>{sP(c.ep,8,v);for(let i=8;i<12;i++)c.ep[i]=i;};
const gMP=c=>gP([c.ep[8]-8,c.ep[9]-8,c.ep[10]-8,c.ep[11]-8],4),sMP=(c,v)=>{const a=[0,0,0,0];sP(a,4,v);for(let i=0;i<8;i++)c.ep[i]=i;for(let i=0;i<4;i++)c.ep[8+i]=8+a[i];};
const gC0=(r)=>{let a=0,x=0;for(let j=7;j>=0;j--)if(r[j]>=4)a+=Cnk[7-j][++x];return a;};
const sC0=(r,a)=>{let x=4,u=0,d=4;for(let j=0;j<8;j++){const cn=Cnk[7-j][x];if(a>=cn){r[j]=d++;a-=cn;x--;}else r[j]=u++;}};
function gE4(ep,lo){let a=0,x=0;const p=[0,0,0,0];for(let j=0;j<12;j++){const v=ep[j];if(v>=lo&&v<lo+4){p[x]=v-lo;a+=Cnk[j][++x];}}return a*24+gP(p,4);}
function sE4(ep,idx,lo){let a=(idx/24)|0;const p=[0,0,0,0];sP(p,4,idx%24);ep.fill(lo===0?4:0);let x=4;for(let j=11;j>=0;j--){const cn=Cnk[j][x];if(a>=cn){a-=cn;x--;ep[j]=lo+p[x];}}}

const m2Sl=new Uint16Array(4096);for(let m=0;m<4096;m++){let c=0,a=0;for(let j=11;j>=0;j--)if((m>>(11-j))&1)a+=Cnk[11-j][++c];if(c===4)m2Sl[m]=a;}
const ESB=Uint8Array.from([1,2,4,8,1,2,4,8,3,6,12,9]),COR=Uint8Array.from(BCO[1]),COF=Uint8Array.from(BCO[2]),COL=Uint8Array.from(BCO[4]),COB=Uint8Array.from(BCO[5]),M3=Uint8Array.from([0,1,2,0,1,2]);

const NT=2187,NF=2048,NS=495,NFS=64430,NE4=11880,NP=40320,NPS=2768;
const twM=new Uint16Array(NT*18),twC=new Uint16Array(NT*16),flM=new Uint16Array(NF*18),slM=new Uint16Array(NS*18),flC=new Uint16Array(NF*16),slC=new Uint16Array(NS*16),slFX=new Uint16Array(NS),sFB=new Uint8Array(16),e4M=new Uint16Array(NE4*18);
for(let s=0;s<16;s++)sFB[s]=SYM[s].eo[8];
{const c=mk(),d1=mk(),d2=mk();
  for(let i=0;i<NT;i++){sTw(c,i);for(let m=0;m<18;m++)twM[i*18+m]=gTw(mulI(d1,c,MV[m]));for(let s=0;s<16;s++)twC[i*16+s]=gTw(mulI(d2,mulI(d1,SYM[s],c),SYM[sInv[s]]));}
  for(let i=0;i<NF;i++){sFl(c,i);for(let m=0;m<18;m++)flM[i*18+m]=gFl(mulI(d1,c,MV[m]));for(let s=0;s<16;s++){let v=0;const si=SYM[sInv[s]];for(let j=0;j<11;j++)v=(v<<1)|c.eo[si.ep[j]];flC[i*16+s]=v;}}
  for(let i=0;i<NS;i++){sSl(c,i);let xm=0;for(let j=0;j<11;j++)xm=(xm<<1)|((c.ep[j]>=8?1:0)^(j>=8?1:0));slFX[i]=xm;for(let m=0;m<18;m++)slM[i*18+m]=gSl(mulI(d1,c,MV[m]));for(let s=0;s<16;s++)slC[i*16+s]=gSl(mulI(d2,mulI(d1,SYM[s],c),SYM[sInv[s]]));}
  for(let i=0;i<NE4;i++){sE4(c.ep,i,0);for(let m=0;m<18;m++)e4M[i*18+m]=gE4(mulI(d1,c,MV[m]).ep,0);}
}
const fR2S=new Int32Array(NF*NS).fill(-1),fS2R=new Int32Array(NFS),fSS=new Uint16Array(NFS);
{let n=0;for(let sl=0;sl<NS;sl++){const sb=sl*NF,cb=sl*16,xm=slFX[sl];for(let fl=0;fl<NF;fl++){const raw=sb+fl;if(fR2S[raw]!==-1)continue;const cl=n++;fS2R[cl]=raw;let sm=0;const f0=fl*16,f1=(fl^xm)*16;for(let s=0;s<16;s++){const r2=slC[cb+s]*NF+flC[(sFB[s]?f1:f0)+s];if(r2===raw)sm|=1<<s;if(fR2S[r2]===-1)fR2S[r2]=(cl<<4)|sInv[s];}fSS[cl]=sm;}}}
const fMv=new Int32Array(NFS*18);
for(let cl=0;cl<NFS;cl++){const r=fS2R[cl],sl=r>>11,fl=r&2047,sb=sl*18,fb=fl*18,cb=cl*18;for(let m=0;m<18;m++)fMv[cb+m]=fR2S[(slM[sb+m]<<11)|flM[fb+m]];}
const fPr=new Uint8Array(NFS).fill(255);
{const q=new Int32Array(NFS);let h=0,t=0;fPr[0]=0;q[t++]=0;while(h<t){const cl=q[h++],d=fPr[cl]+1,cb=cl*18;for(let m=0;m<18;m++){const c2=fMv[cb+m]>>4;if(fPr[c2]===255){fPr[c2]=d;q[t++]=c2;}}}}

function bDC(nC,nR,sM,rM,rC,sfT,mx,qs){
  const cap=mx+1,p=new Uint8Array(nC*nR).fill(cap),q=new Int32Array(qs);let h=0,t=0,ls=0;p[0]=0;q[t++]=0;
  while(h<t){const idx=q[h++],d=p[idx];if(d===mx-1){ls=h-1;break;}const nd=d+1,cl=(idx/nR)|0,r=idx-cl*nR,cb=cl*18,rb=r*18;
    for(let m=0;m<18;m++){const sm=sM[cb+m],c2=sm>>4,s2=sm&15,r2=rC[rM[rb+m]*16+s2],i2=c2*nR+r2;
      if(p[i2]===cap){p[i2]=nd;q[t++]=i2;const sf=sfT[c2];if(sf!==1)for(let ss=1;ss<16;ss++)if((sf>>ss)&1){const i3=c2*nR+rC[r2*16+ss];if(p[i3]===cap){p[i3]=nd;q[t++]=i3;}}}}}
  for(let qi=ls;qi<t;qi++){const idx=q[qi],cl=(idx/nR)|0,r=idx-cl*nR,cb=cl*18,rb=r*18;
    for(let m=0;m<18;m++){const sm=sM[cb+m],c2=sm>>4,s2=sm&15,r2=rC[rM[rb+m]*16+s2],i2=c2*nR+r2;
      if(p[i2]===cap){p[i2]=mx;const sf=sfT[c2];if(sf!==1)for(let ss=1;ss<16;ss++)if((sf>>ss)&1){const i3=c2*nR+rC[r2*16+ss];if(p[i3]===cap)p[i3]=mx;}}}}
  return p;
}
const pr1=bDC(NFS,NT,fMv,twM,twC,fSS,8,860000);

const cpR2S=new Int32Array(NP).fill(-1),cpS2R=new Int32Array(NPS),cpSS=new Uint16Array(NPS),cpM18=new Int32Array(NPS*18),cpM10=new Int32Array(NPS*10);
const epR2S=new Int32Array(NP).fill(-1),epS2R=new Int32Array(NPS),epSS=new Uint16Array(NPS),epM10=new Int32Array(NPS*10),pPar=new Uint8Array(NP);
{const c=mk(),d1=mk(),d2=mk();let nc=0,ne=0;
  for(let i=0;i<NP;i++){sCP(c,i);let pa=0;for(let a=0;a<7;a++)for(let b=a+1;b<8;b++)if(c.cp[a]>c.cp[b])pa^=1;pPar[i]=pa;
    if(cpR2S[i]===-1){const cl=nc++;cpS2R[cl]=i;let sm=0;for(let s=0;s<16;s++){const j=gCP(mulI(d2,mulI(d1,SYM[s],c),SYM[sInv[s]]));if(j===i)sm|=1<<s;if(cpR2S[j]===-1)cpR2S[j]=(cl<<4)|sInv[s];}cpSS[cl]=sm;}
    if(epR2S[i]===-1){const cl=ne++;epS2R[cl]=i;sEP(c,i);let sm=0;for(let s=0;s<16;s++){const j=gEP(mulI(d2,mulI(d1,SYM[s],c),SYM[sInv[s]]));if(j===i)sm|=1<<s;if(epR2S[j]===-1)epR2S[j]=(cl<<4)|sInv[s];}epSS[cl]=sm;}}
  for(let cl=0;cl<NPS;cl++){sCP(c,cpS2R[cl]);for(let m=0;m<18;m++)cpM18[cl*18+m]=cpR2S[gCP(mulI(d1,c,MV[m]))];for(let m=0;m<10;m++)cpM10[cl*10+m]=cpM18[cl*18+UD[m]];
    sEP(c,epS2R[cl]);for(let m=0;m<10;m++)epM10[cl*10+m]=epR2S[gEP(mulI(d1,c,MV[UD[m]]))];}
}
const mpM=new Uint8Array(240),mpC=new Uint8Array(384),ccM=new Uint8Array(700),ccC=new Uint8Array(1120),ecM=new Uint8Array(700),ecC=new Uint8Array(1120);
const P2C=[1,0,1,0,0,1,0,1,0,0],P2E=[1,0,1,1,1,1,0,1,1,1];
{const c=mk(),d1=mk(),d2=mk();
  for(let i=0;i<24;i++){sMP(c,i);for(let m=0;m<10;m++)mpM[i*10+m]=gMP(mulI(d1,c,MV[UD[m]]));for(let s=0;s<16;s++)mpC[i*16+s]=gMP(mulI(d2,mulI(d1,SYM[s],c),SYM[sInv[s]]));}
  for(let i=0;i<70;i++){sC0(c.cp,i);for(let m=0;m<10;m++)ccM[i*10+m]=gC0(mulI(d1,c,MV[UD[m]]).cp);for(let s=0;s<16;s++)ccC[i*16+s]=gC0(mulI(d2,mulI(d1,SYM[s],c),SYM[sInv[s]]).cp);
    sC0(c.ep,i);for(let j=8;j<12;j++)c.ep[j]=j;for(let m=0;m<10;m++)ecM[i*10+m]=gC0(mulI(d1,c,MV[UD[m]]).ep);for(let s=0;s<16;s++)ecC[i*16+s]=gC0(mulI(d2,mulI(d1,SYM[s],c),SYM[sInv[s]]).ep);}
}
const ccpM=new Uint8Array(1400),ccpC=new Uint8Array(2240),ecpM=new Uint8Array(1400),ecpC=new Uint8Array(2240);
for(let x=0;x<70;x++)for(let p=0;p<2;p++){const idx=x*2+p;for(let m=0;m<10;m++){ccpM[idx*10+m]=ccM[x*10+m]*2+(p^P2C[m]);ecpM[idx*10+m]=ecM[x*10+m]*2+(p^P2E[m]);}for(let s=0;s<16;s++){ccpC[idx*16+s]=ccC[x*16+s]*2+p;ecpC[idx*16+s]=ecC[x*16+s]*2+p;}}
const mUD=new Uint16Array(40320);{const ep=new Uint8Array(12),dp=[0,0,0,0];for(let u=0;u<1680;u++){sE4(ep,u,0);const ds=[];for(let j=0;j<8;j++)if(ep[j]>=4)ds.push(j);for(let d=0;d<24;d++){sP(dp,4,d,4);for(let k=0;k<4;k++)ep[ds[k]]=dp[k];mUD[u*24+d]=gP(ep,8);}}}
const cp2CC=new Uint8Array(NP),ep2EC=new Uint8Array(NP);{const c=mk();for(let i=0;i<NP;i++){sCP(c,i);cp2CC[i]=gC0(c.cp);sEP(c,i);ep2EC[i]=gC0(c.ep);}}
function bS10(nC,nR,sM,rM,rC,sfT){
  const sz=nC*nR,p=new Uint8Array(sz).fill(255),q=new Int32Array(sz);let h=0,t=0;p[0]=0;q[t++]=0;
  while(h<t){const idx=q[h++],d=p[idx]+1,cl=(idx/nR)|0,r=idx-cl*nR,cb=cl*10,rb=r*10;
    for(let m=0;m<10;m++){const sm=sM[cb+m],c2=sm>>4,s2=sm&15,r2=rC[rM[rb+m]*16+s2],i2=c2*nR+r2;
      if(p[i2]===255){p[i2]=d;q[t++]=i2;const sf=sfT[c2];if(sf!==1)for(let ss=1;ss<16;ss++)if((sf>>ss)&1){const i3=c2*nR+rC[r2*16+ss];if(p[i3]===255){p[i3]=d;q[t++]=i3;}}}}}
  return p;
}
const mcP=bS10(NPS,24,cpM10,mpM,mpC,cpSS),meP=bS10(NPS,24,epM10,mpM,mpC,epSS),epCCP=bS10(NPS,140,epM10,ccpM,ccpC,epSS),cpECP=bS10(NPS,140,cpM10,ecpM,ecpC,cpSS),corP=bDC(NPS,NT,cpM18,twM,twC,cpSS,8,220000);

const N1=Array.from({length:7},(_,l)=>{const a=[];for(let f=0;f<6;f++)if(l===6||(f!==l&&f!==l-3))for(let p=0;p<3;p++)a.push(f*3+p);return Uint8Array.from(a);});
const N1N=Array.from({length:7},(_,l)=>{const a=[];for(let f=0;f<6;f++)if(l===6||(f!==l&&f!==l-3))for(let p=0;p<3;p++){const m=f*3+p;if(S2U[m]<0)a.push(m);}return Uint8Array.from(a);});
const UF=Uint8Array.from(UD.map(m=>(m/3)|0));
const N2=Array.from({length:7},(_,l)=>{const a=[];for(let m=0;m<10;m++){const f=UF[m];if(l===6||(f!==l&&f!==l-3))a.push(m);}return Uint8Array.from(a);});
const N2F=Array.from({length:7},(_,l)=>{const a=[];for(let m=0;m<10;m++){const f=UF[m];if(l===6||f!==l)a.push(m);}return Uint8Array.from(a);});

const pth=new Int8Array(32),pPth=new Int8Array(16),u4A=new Int32Array(32),d4A=new Int32Array(32),e4A=new Int32Array(32),cpSA=new Int32Array(32),u4B=new Int32Array(32),d4B=new Int32Array(32),e4B=new Int32Array(32),cpSB=new Int32Array(32);
const bM=new Uint8Array(324),bFT=new Int32Array(324),bIx=new Int32Array(324),bH=new Uint8Array(324);
const pCb=Array.from({length:10},()=>mk()),lA=mk(),lB=mk();

let gW=0,gWC=0,gBL=25,gBM=null,gCb=null,gPL=0,gMn=0,gMx=0,gMD2=12,gCA=0,gCI=0,gCL=-1;
let vCP=0,vE4A=0,vE4B=0,vUDA=0,vUDB=0,iCP=false,iE4A=false,iE4B=false,iUDA=false,iUDB=false;

function lMul(d,m,s){
  const M=MV[m],mc=M.cp,mo=M.co,me=M.ep,mf=M.eo,sc=s.cp,so=s.co,se=s.ep,sf=s.eo,dc=d.cp,do_=d.co,de=d.ep,df=d.eo;
  for(let i=0;i<8;i++){const x=sc[i];dc[i]=mc[x];const o=mo[x]+so[i];do_[i]=o>=3?o-3:o;}
  for(let i=0;i<12;i++){const x=se[i];de[i]=me[x];df[i]=mf[x]^sf[i];}
}
function advCP(dp,act){
  if(!iCP){
    if(gPL===0)cpSA[0]=cpR2S[gCP(pCb[0])];
    else{const pr=pCb[gPL-1];lMul(lA,gCL,pr);lMul(lB,gCL+2,pr);cpSA[0]=cpR2S[gCP(lA)];cpSB[0]=cpR2S[gCP(lB)];}
    iCP=true;vCP=0;
  }
  for(let i=vCP;i<dp;i++){
    const m=pth[i];
    if(act&1){const p=cpSA[i],cm=cpM18[(p>>4)*18+sMv[(p&15)*18+m]];cpSA[i+1]=((cm>>4)<<4)|sMul[(cm&15)*16+(p&15)];}
    if(act&2){const p=cpSB[i],cm=cpM18[(p>>4)*18+sMv[(p&15)*18+m]];cpSB[i+1]=((cm>>4)<<4)|sMul[(cm&15)*16+(p&15)];}
  }
  vCP=dp;
}
function recSol(d1,d2,uB){
  const tot=d1+d2+gPL;if(tot>=gBL)return;
  const rs=new Array(tot);for(let i=0;i<d1+d2;i++)rs[i]=pth[i];
  if(gPL>0){rs[d1+d2]=uB?gCL+2:gCL;for(let i=1;i<gPL;i++)rs[d1+d2+i]=pPth[gPL-1-i];}
  const out=new Array(tot);
  if(gCI)for(let i=0;i<tot;i++)out[i]=axIM[gCA*18+IMV[rs[tot-1-i]]];
  else for(let i=0;i<tot;i++)out[i]=axIM[gCA*18+rs[i]];
  let ch=gCb;for(let i=0;i<tot;i++)ch=mul(ch,MV[out[i]]);
  if(!isSolved(ch))return;
  gBL=tot;gBM=out;
}
function ph2(dp,tg,cC,cY,eC,eY,mp,ccp,ecp,ls,fi){
  gW++;if(tg===0)return cC===0&&eC===0&&mp===0;
  const nm=fi?N2F[ls]:N2[ls],t1=tg-1;
  for(let i=0,L=nm.length;i<L;i++){
    const m=nm[i],nmp=mpM[mp*10+m],nccp=ccpM[ccp*10+m],necp=ecpM[ecp*10+m];
    const cm=cpM10[cC*10+sMvU[cY*10+m]],ncC=cm>>4,ncY=sMul[(cm&15)*16+cY];
    if(mcP[ncC*24+mpC[nmp*16+ncY]]>t1||cpECP[ncC*140+ecpC[necp*16+ncY]]>t1)continue;
    const em=epM10[eC*10+sMvU[eY*10+m]],neC=em>>4,neY=sMul[(em&15)*16+eY];
    if(meP[neC*24+mpC[nmp*16+neY]]>t1||epCCP[neC*140+ccpC[nccp*16+neY]]>t1)continue;
    pth[dp]=UD[m];if(ph2(dp+1,t1,ncC,ncY,neC,neY,nmp,nccp,necp,UF[m],false))return true;
  }
  return false;
}
function chkT(d1,uB){
  const mD2=Math.min(gBL-1-gPL-d1,gMD2);if(mD2<0)return;
  const cpS=uB?cpSB[d1]:cpSA[d1],cC=cpS>>4,cY=cpS&15;
  if(corP[cC*NT]>mD2)return;
  let e4;
  if(!uB){if(!iE4A){e4A[0]=gE4((gPL===0?pCb[0]:lA).ep,8);iE4A=true;vE4A=0;}for(let i=vE4A;i<d1;i++)e4A[i+1]=e4M[e4A[i]*18+pth[i]];vE4A=d1;e4=e4A[d1];}
  else{if(!iE4B){e4B[0]=gE4(lB.ep,8);iE4B=true;vE4B=0;}for(let i=vE4B;i<d1;i++)e4B[i+1]=e4M[e4B[i]*18+pth[i]];vE4B=d1;e4=e4B[d1];}
  const mp=e4%24,dA=mcP[cC*24+mpC[mp*16+cY]];if(dA>mD2)return;
  let u4,d4;
  if(!uB){if(!iUDA){const cb=gPL===0?pCb[0]:lA;u4A[0]=gE4(cb.ep,0);d4A[0]=gE4(cb.ep,4);iUDA=true;vUDA=0;}for(let i=vUDA;i<d1;i++){const m=pth[i];u4A[i+1]=e4M[u4A[i]*18+m];d4A[i+1]=e4M[d4A[i]*18+m];}vUDA=d1;u4=u4A[d1];d4=d4A[d1];}
  else{if(!iUDB){u4B[0]=gE4(lB.ep,0);d4B[0]=gE4(lB.ep,4);iUDB=true;vUDB=0;}for(let i=vUDB;i<d1;i++){const m=pth[i];u4B[i+1]=e4M[u4B[i]*18+m];d4B[i+1]=e4M[d4B[i]*18+m];}vUDB=d1;u4=u4B[d1];d4=d4B[d1];}
  const ep=mUD[u4*24+d4%24],epS=epR2S[ep],eC=epS>>4,eY=epS&15,dB=meP[eC*24+mpC[mp*16+eY]];if(dB>mD2)return;
  const ccp=ccC[cp2CC[cpS2R[cC]]*16+sInv[cY]]*2+pPar[cpS2R[cC]],dC=epCCP[eC*140+ccpC[ccp*16+eY]];if(dC>mD2)return;
  const ecp=ep2EC[ep]*2+pPar[ep],dD=cpECP[cC*140+ecpC[ecp*16+cY]];if(dD>mD2)return;
  const d2m=Math.max(dA,dB,dC,dD);if(d2m===0){recSol(d1,0,uB);return;}
  const ls=d1===0?6:(pth[d1-1]/3)|0;
  for(let d2=d2m;d2<=Math.min(gBL-1-gPL-d1,gMD2);d2++){if(ph2(d1,d2,cC,cY,eC,eY,mp,ccp,ecp,ls,true)){recSol(d1,d2,uB);return;}if(gW>=gWC)return;}
}
function stP2(d1,act){if(gBL-1-gPL-d1<0)return;advCP(d1,act);if(act&1)chkT(d1,false);if((act&2)&&gW<gWC)chkT(d1,true);}

function ph1(dp,tg,fC,fY,tw,act,ls){
  gW++;if(gW>=gWC)return;
  const rem=gBL-1-gPL-dp;if(rem<tg)return;
  if(tg===1){
    const nm=N1N[ls],sb=fY*18,fb=fC*18,tb=tw*18;
    for(let i=0,L=nm.length;i<L;i++){
      const m=nm[i],ms=sMv[sb+m];if((fMv[fb+ms]>>4)!==0||twM[tb+ms]!==0)continue;
      pth[dp]=m;if(vCP>dp)vCP=dp;if(vE4A>dp)vE4A=dp;if(vE4B>dp)vE4B=dp;if(vUDA>dp)vUDA=dp;if(vUDB>dp)vUDB=dp;
      stP2(dp+1,act);if(gW>=gWC||gBL-1-gPL-dp<1)return;
    }
    return;
  }
  if(tg===0){if(fC===0&&tw===0)stP2(0,act);return;}
  const nm=N1[ls],L=nm.length,t1=tg-1,r1=rem-1,sb=fY*18,fb=fC*18,tb=tw*18;
  if(t1<=8){
    const off=dp*18;let cnt=0;
    if(t1===8){
      for(let i=0;i<L;i++){const ms=sMv[sb+nm[i]],fm=fMv[fb+ms],nt=twC[twM[tb+ms]*16+(fm&15)];bFT[off+i]=(nt<<20)|fm;bIx[off+i]=(fm>>4)*NT+nt;}
      for(let i=0;i<L;i++)bH[off+i]=pr1[bIx[off+i]];
      for(let i=0;i<L;i++){
        if(bH[off+i]>8)continue;
        const m=nm[i],ft=bFT[off+i],nt=ft>>>20,nf=(ft>>4)&65535,nY=sMul[(ft&15)*16+fY];
        pth[dp]=m;if(vCP>dp)vCP=dp;if(vE4A>dp)vE4A=dp;if(vE4B>dp)vE4B=dp;if(vUDA>dp)vUDA=dp;if(vUDB>dp)vUDB=dp;
        ph1(dp+1,8,nf,nY,nt,act,(m/3)|0);
        if(vCP>dp)vCP=dp;if(gW>=gWC||gBL-1-gPL-dp<tg)return;
      }
      return;
    }
    for(let i=0;i<L;i++){
      const m=nm[i],ms=sMv[sb+m],fm=fMv[fb+ms],nf=fm>>4;
      if(fPr[nf]>t1)continue;
      const nt=twC[twM[tb+ms]*16+(fm&15)];
      bM[off+cnt]=m;bFT[off+cnt]=(nt<<20)|fm;bIx[off+cnt]=nf*NT+nt;cnt++;
    }
    for(let i=0;i<cnt;i++)bH[off+i]=pr1[bIx[off+i]];
    const uC=r1<=8;let cpR=false,pA=0,pB=0;
    for(let i=0;i<cnt;i++){
      if(bH[off+i]>t1)continue;
      const m=bM[off+i],ft=bFT[off+i],nt=ft>>>20,nf=(ft>>4)&65535,nY=sMul[(ft&15)*16+fY];
      let cA=act;
      if(uC){
        if(!cpR){if(!iCP||vCP<dp)advCP(dp,act);pA=cpSA[dp];pB=cpSB[dp];cpR=true;}
        const tR=twC[nt*16+sInv[nY]];cA=0;
        if(act&1){const y=pA&15,cm=cpM18[(pA>>4)*18+sMv[y*18+m]],nc=cm>>4,ny=sMul[(cm&15)*16+y];if(corP[nc*NT+twC[tR*16+ny]]<=r1){cpSA[dp+1]=(nc<<4)|ny;cA|=1;}}
        if(act&2){const y=pB&15,cm=cpM18[(pB>>4)*18+sMv[y*18+m]],nc=cm>>4,ny=sMul[(cm&15)*16+y];if(corP[nc*NT+twC[tR*16+ny]]<=r1){cpSB[dp+1]=(nc<<4)|ny;cA|=2;}}
        if(cA===0)continue;vCP=dp+1;
      }else if(vCP>dp)vCP=dp;
      pth[dp]=m;if(vE4A>dp)vE4A=dp;if(vE4B>dp)vE4B=dp;if(vUDA>dp)vUDA=dp;if(vUDB>dp)vUDB=dp;
      ph1(dp+1,t1,nf,nY,nt,cA,(m/3)|0);
      if(vCP>dp)vCP=dp;if(gW>=gWC||gBL-1-gPL-dp<tg)return;
    }
  }else{
    for(let i=0;i<L;i++){
      const m=nm[i],ms=sMv[sb+m],fm=fMv[fb+ms],ns=fm&15,nt=twC[twM[tb+ms]*16+ns];
      pth[dp]=m;if(vCP>dp)vCP=dp;if(vE4A>dp)vE4A=dp;if(vE4B>dp)vE4B=dp;if(vUDA>dp)vUDA=dp;if(vUDB>dp)vUDB=dp;
      ph1(dp+1,t1,fm>>4,sMul[ns*16+fY],nt,act,(m/3)|0);
      if(gW>=gWC||gBL-1-gPL-dp<tg)return;
    }
  }
}
function lnP1(fC,fY,tw,act){
  const hi=Math.min(gMx,gBL-1-gPL),h=pr1[fC*NT+tw];if(h>hi)return;
  iCP=iE4A=iE4B=iUDA=iUDB=false;
  for(let d1=h>gMn?h:gMn;d1<=hi&&gPL+d1<gBL&&gW<gWC;d1++){vCP=vE4A=vE4B=vUDA=vUDB=0;ph1(0,d1,fC,fY,tw,act,6);}
}
const cTw=(cp,co,C)=>((((((M3[co[0]+C[cp[0]]]*3+M3[co[1]+C[cp[1]]])*3+M3[co[2]+C[cp[2]]])*3+M3[co[3]+C[cp[3]]])*3+M3[co[4]+C[cp[4]]])*3+M3[co[5]+C[cp[5]]])*3+M3[co[6]+C[cp[6]]]);
function runPre(dp,ls){
  if(gW>=gWC||gPL+gMn>=gBL)return;
  if(gPL===0){const cb=pCb[0],fs=fR2S[(gSl(cb)<<11)|gFl(cb)],fC=fs>>4,fY=fs&15;lnP1(fC,fY,twC[gTw(cb)*16+fY],1);return;}
  if(dp===gPL-1){
    gW++;const cb=pCb[dp],ep=cb.ep,eo=cb.eo,cp=cb.cp,co=cb.co;
    let sM=0,fl=0,mR=0,mF=0,mL=0,mB=0;
    for(let j=0;j<12;j++){const bt=1<<(11-j),e=ep[j];if(e>=8)sM|=bt;if(j<11)fl=(fl<<1)|eo[j];const s=ESB[e];if(s&1)mR|=bt;if(s&2)mF|=bt;if(s&4)mL|=bt;if(s&8)mB|=bt;}
    const hi=Math.min(gMx,gBL-1-gPL);
    if(ls!==1&&ls!==4){const fs=fR2S[(m2Sl[sM^mR]<<11)|fl],fC=fs>>4;if(fPr[fC]<=hi){const fY=fs&15;gCL=3;lnP1(fC,fY,twC[cTw(cp,co,COR)*16+fY],3);}}
    if(ls!==2&&ls!==5&&gW<gWC){const fs=fR2S[(m2Sl[sM^mF]<<11)|(fl^(mF>>1))],fC=fs>>4;if(fPr[fC]<=hi){const fY=fs&15;gCL=6;lnP1(fC,fY,twC[cTw(cp,co,COF)*16+fY],3);}}
    if(ls!==4&&gW<gWC){const fs=fR2S[(m2Sl[sM^mL]<<11)|fl],fC=fs>>4;if(fPr[fC]<=hi){const fY=fs&15;gCL=12;lnP1(fC,fY,twC[cTw(cp,co,COL)*16+fY],3);}}
    if(ls!==5&&gW<gWC){const fs=fR2S[(m2Sl[sM^mB]<<11)|(fl^(mB>>1))],fC=fs>>4;if(fPr[fC]<=hi){const fY=fs&15;gCL=15;lnP1(fC,fY,twC[cTw(cp,co,COB)*16+fY],3);}}
    return;
  }
  const nm=N1[ls],src=pCb[dp],dst=pCb[dp+1];
  for(let i=0,L=nm.length;i<L;i++){const m=nm[i];lMul(dst,m,src);pPth[dp]=m;runPre(dp+1,(m/3)|0);if(gW>=gWC||gPL+gMn>=gBL)return;}
}
function runStg(st,pL,mn,mx,cap,d2c,im){
  if(st.w>=cap||pL+mn>=st.bl)return;
  gCb=st.c;gW=st.w;gWC=cap;gBL=st.bl;gBM=st.bm;gPL=pL;gMn=mn;gMx=mx;gMD2=d2c;
  for(let v=0;v<6&&gW<gWC;v++){
    const iv=v&1;if(im!==-1&&iv!==im)continue;if(im===-1&&pL===mn&&pL===mx&&iv===1)continue;
    const bv=st.bv[v];gCA=bv.a;gCI=bv.i;
    pCb[0].cp.set(bv.c.cp);pCb[0].co.set(bv.c.co);pCb[0].ep.set(bv.c.ep);pCb[0].eo.set(bv.c.eo);
    runPre(0,6);
  }
  st.w=gW;st.bl=gBL;st.bm=gBM;
}

const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const ids=readdirSync(I).sort();
const S1=[[0,0,10,12],[1,0,11,7],[2,0,10,7],[3,0,9,7],[4,0,8,7],[0,11,12,7],[5,0,7,7]];
const S2=[[1,12,12,-1],[2,11,11,-1],[3,10,10,-1],[4,9,9,-1],[5,8,8,-1],[0,13,13,-1],[1,13,13,0],[2,12,12,0],[3,11,11,0],[4,10,10,0],[5,9,9,0],[1,13,13,1],[2,12,12,1],[3,11,11,1],[4,10,10,1],[5,9,9,1],[6,6,6,-1],[6,7,7,0],[6,7,7,1],[0,14,14,0],[0,14,14,1]];
const TOTAL_WORK=38000000;

const stList=ids.map(id=>{
  const c=fromF(readFileSync(join(I,id,'cube.txt'),'utf8').trim());
  if(isSolved(c))return{id,c,bv:[],bl:0,bm:[],w:0,si:S2.length};
  const ci=invC(c),bv=[];
  for(let a=0;a<3;a++)for(let iv=0;iv<2;iv++)bv.push({a,i:iv,c:mul(mul(AX[a],iv?ci:c),AXI[a])});
  return{id,c,bv,bl:25,bm:null,w:0,si:0};
});
for(const st of stList){
  if(st.bl===0)continue;
  for(const[p,lo,hi,d2c]of S1){if(p===5&&st.bl<=16)break;runStg(st,p,lo,hi,2000000,st.bl>19?18:d2c,-1);}
  if(!st.bm)runStg(st,0,0,13,5000000,18,-1);
}
let gw=stList.reduce((a,s)=>a+s.w,0);
while(gw<TOTAL_WORK){
  let bi=-1,bp=-1e18;
  for(let i=0;i<stList.length;i++){
    const s=stList[i];if(s.si>=S2.length||s.bl<=16)continue;
    const d13=s.si<6;
    const pr=s.bl>=18?(d13?2e9:1e9)+s.bl*1e6-s.si*1e4-i:s.bl*1e6-s.si*1e4-i;
    if(pr>bp){bp=pr;bi=i;}
  }
  if(bi<0)break;
  const s=stList[bi],[p,lo,hi,im]=S2[s.si++],bw=s.w;
  runStg(s,p,lo,hi,s.w+Math.min(TOTAL_WORK-gw,12000000),8,im);
  gw+=s.w-bw;
}
for(const st of stList){
  mkdirSync(join(O,st.id),{recursive:true});
  writeFileSync(join(O,st.id,'solution.txt'),(st.bm?st.bm.map(m=>MN[m]).join(' '):'')+'\n');
}
