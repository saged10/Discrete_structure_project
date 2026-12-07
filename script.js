const $=s=>document.querySelector(s);
const esc=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const VARS=['p','q','r','s'];
let N=3,cols=[],act=null,fresh=-1;

/* ---------- Parser ---------- */
function norm(s){return s.replace(/<->|<=>/g,'↔').replace(/->|=>/g,'→').replace(/[~!]/g,'¬').replace(/[&^]/g,'∧').replace(/\|/g,'∨').replace(/xor|\+/gi,'⊕');}
function tokenize(src,n){
  const t=[],ok=VARS.slice(0,n);
  for(let i=0;i<src.length;i++){
    const c=src[i];
    if(/\s/.test(c))continue;
    if('()¬∧∨⊕→↔'.includes(c)){t.push({k:c,pos:i});continue;}
    if(c==='T'||c==='F'){t.push({k:'c',v:c==='T',pos:i});continue;}
    const l=c.toLowerCase();
    if(VARS.includes(l)){
      if(!ok.includes(l))throw new Error(`Proposition “${l}” is not active. Available: ${ok.join(', ')}.`);
      t.push({k:'v',v:l,pos:i});continue;}
    throw new Error(`Unexpected symbol “${c}” at position ${i+1}.`);
  }
  return t;
}
function parse(src,n){
  const tk=tokenize(norm(src),n);
  if(!tk.length)throw new Error('The expression is empty.');
  let i=0;const pk=()=>tk[i];
  const d=t=>!t?'the end of the expression':`“${t.k==='c'?(t.v?'T':'F'):t.k==='v'?t.v:t.k}”`;
  function iff(){let l=imp();while(pk()&&pk().k==='↔'){i++;l={t:'iff',a:l,b:imp()};}return l;}
  function imp(){const l=or();if(pk()&&pk().k==='→'){i++;return{t:'imp',a:l,b:imp()};}return l;}
  function or(){let l=xr();while(pk()&&pk().k==='∨'){i++;l={t:'or',a:l,b:xr()};}return l;}
  function xr(){let l=and();while(pk()&&pk().k==='⊕'){i++;l={t:'xor',a:l,b:and()};}return l;}
  function and(){let l=un();while(pk()&&pk().k==='∧'){i++;l={t:'and',a:l,b:un()};}return l;}
  function un(){
    const x=pk();
    if(!x)throw new Error('The expression ends too early. An operand is missing.');
    if(x.k==='¬'){i++;return{t:'not',a:un()};}
    if(x.k==='('){i++;const e=iff();if(!pk()||pk().k!==')')throw new Error('Missing closing parenthesis “)”.');i++;return e;}
    if(x.k==='v'){i++;return{t:'var',n:x.v};}
    if(x.k==='c'){i++;return{t:'const',v:x.v};}
    throw new Error(`Expected a proposition, T, F, “¬” or “(” but found ${d(x)} at position ${x.pos+1}.`);
  }
  const e=iff();
  if(i<tk.length){const x=pk();throw new Error(x.k===')'?`Unmatched closing parenthesis at position ${x.pos+1}.`:`Missing operator before ${d(x)} at position ${x.pos+1}.`);}
  return e;
}

/* ---------- AST helpers ---------- */
const PR={iff:0,imp:1,or:2,xor:2.5,and:3,not:4,var:5,const:5},SYM={and:'∧',or:'∨',xor:'⊕',imp:'→',iff:'↔'};
function str(n){
  if(n.t==='var')return n.n;
  if(n.t==='const')return n.v?'T':'F';
  if(n.t==='not')return '¬'+(PR[n.a.t]<5&&n.a.t!=='not'?'('+str(n.a)+')':str(n.a));
  const p=PR[n.t],w=c=>{const s=str(c),cp=PR[c.t];
    const need=(n.t==='and'||n.t==='or')?(cp<p||(n.t==='or'&&(c.t==='and'||c.t==='xor'))):(n.t==='xor'?cp<4:cp<=p);
    return need?'('+s+')':s;};
  return w(n.a)+' '+SYM[n.t]+' '+w(n.b);
}
function ev(n,e){switch(n.t){
  case'var':return e[n.n];case'const':return n.v;case'not':return !ev(n.a,e);
  case'and':return ev(n.a,e)&&ev(n.b,e);case'or':return ev(n.a,e)||ev(n.b,e);
  case'imp':return !ev(n.a,e)||ev(n.b,e);case'iff':return ev(n.a,e)===ev(n.b,e);case'xor':return ev(n.a,e)!==ev(n.b,e);}}
function varsOf(n,s=new Set()){if(n.t==='var')s.add(n.n);else{if(n.a)varsOf(n.a,s);if(n.b)varsOf(n.b,s);}return s;}
function rows(vs){const k=vs.length,o=[];for(let i=0;i<(1<<k);i++){const e={};vs.forEach((v,j)=>e[v]=((i>>(k-1-j))&1)===0);o.push(e);}return o;}

/* ---------- Proof engine ---------- */
const C=v=>({t:'const',v}),NOT=a=>({t:'not',a}),B=(t,a,b)=>({t,a,b});
function rule(n){
  const isC=(x,v)=>x.t==='const'&&x.v===v;
  if(n.t==='xor')return[B('and',B('or',n.a,n.b),NOT(B('and',n.a,n.b))),'xor'];
  if(n.t==='iff')return[B('and',B('imp',n.a,n.b),B('imp',n.b,n.a)),'bicond'];
  if(n.t==='imp')return[B('or',NOT(n.a),n.b),'impl'];
  if(n.t==='not'){const a=n.a;
    if(a.t==='not')return[a.a,'dneg'];
    if(a.t==='and')return[B('or',NOT(a.a),NOT(a.b)),'demorgan'];
    if(a.t==='or')return[B('and',NOT(a.a),NOT(a.b)),'demorgan'];
    if(a.t==='const')return[C(!a.v),'negconst'];}
  if(n.t==='and'){
    if(isC(n.a,false)||isC(n.b,false))return[C(false),'dom'];
    if(isC(n.a,true))return[n.b,'ident'];
    if(isC(n.b,true))return[n.a,'ident'];}
  if(n.t==='or'){
    if(isC(n.a,true)||isC(n.b,true))return[C(true),'dom'];
    if(isC(n.a,false))return[n.b,'ident'];
    if(isC(n.b,false))return[n.a,'ident'];}
  return null;
}
function once(n){
  const r=rule(n);if(r)return r;
  if(n.t==='not'){const s=once(n.a);return s&&[NOT(s[0]),s[1]];}
  if(n.a){let s=once(n.a);if(s)return[B(n.t,s[0],n.b),s[1]];s=once(n.b);if(s)return[B(n.t,n.a,s[0]),s[1]];}
  return null;
}
function toTerms(n){
  if(n.t==='const')return n.v?[[]]:[];
  if(n.t==='var')return[[{v:n.n,neg:false}]];
  if(n.t==='not')return[[{v:n.a.n,neg:true}]];
  const x=toTerms(n.a),y=toTerms(n.b);
  if(n.t==='or')return x.concat(y);
  const o=[];x.forEach(a=>y.forEach(b=>o.push(a.concat(b))));return o;
}
const lit=l=>(l.neg?'¬':'')+l.v,lk=l=>l.v+(l.neg?'1':'0'),cmp=(x,y)=>x<y?-1:x>y?1:0;
function tstr(T){
  if(!T.length)return 'F';
  return T.map(t=>!t.length?'T':(T.length>1&&t.length>1?'('+t.map(lit).join(' ∧ ')+')':t.map(lit).join(' ∧ '))).join(' ∨ ');
}
const sortT=T=>T.map(t=>[...t].sort((a,b)=>cmp(lk(a),lk(b)))).sort((a,b)=>a.length-b.length||cmp(a.map(lk).join(),b.map(lk).join()));
const key=T=>JSON.stringify(sortT(T));
function normalize(ast){
  const steps=[];let cur=ast,last=str(ast);
  const push=(e,law)=>{if(e!==last){steps.push({e,law});last=e;}};
  for(let g=0;g<80;g++){const r=once(cur);if(!r)break;cur=r[0];push(str(cur),r[1]);}
  let T=toTerms(cur);push(tstr(T),'distrib');
  let T2=T.map(t=>t.filter((l,i)=>t.findIndex(m=>lk(m)===lk(l))===i));
  if(JSON.stringify(T2)!==JSON.stringify(T)){T=T2;push(tstr(T),'idem');}
  T2=T.filter(t=>!t.some(l=>t.some(m=>m.v===l.v&&m.neg!==l.neg)));
  if(T2.length!==T.length){T=T2;push(tstr(T),'compl');}
  const tk=t=>t.map(lk).sort().join(),seen=new Set();
  T2=T.filter(t=>{const k=tk(t);if(seen.has(k))return false;seen.add(k);return true;});
  if(T2.length!==T.length){T=T2;push(tstr(T),'idem2');}
  T2=T.filter((t,i)=>!T.some((u,j)=>j!==i&&u.length<t.length&&u.every(l=>t.some(m=>lk(m)===lk(l)))));
  if(T2.length!==T.length){T=T2;push(tstr(T),'absorb');}
  T=sortT(T);push(tstr(T),'comm');
  return{steps,T};
}
function expand(T,vs){
  const steps=[];let last=tstr(sortT(T));
  vs.forEach(x=>{
    let ch=false;const o=[];
    T.forEach(t=>{if(t.some(l=>l.v===x))o.push(t);else{ch=true;o.push([...t,{v:x,neg:false}],[...t,{v:x,neg:true}]);}});
    T=o;
    if(ch){const e=tstr(sortT(T));if(e!==last){steps.push({e,law:'expand',x});last=e;}}
  });
  return{steps,T:sortT(T)};
}
function equivalentAst(L,R){
  const vs=[...new Set([...varsOf(L),...varsOf(R)])].sort();
  return rows(vs).every(e=>ev(L,e)===ev(R,e));
}
function prove(L,R){
  // The algebraic normalizer is an explanation engine, not the authority on
  // semantic equivalence. Guard it with an independent truth-table check so
  // a malformed intermediate term can never produce a false proof.
  if(!equivalentAst(L,R))return null;
  const a=normalize(L),b=normalize(R);
  let sa=a.steps,sb=b.steps,Ta=a.T,Tb=b.T;
  if(key(Ta)!==key(Tb)){
    const vs=[...new Set([...Ta,...Tb].flat().map(l=>l.v))].sort();
    const ea=expand(Ta,vs),eb=expand(Tb,vs);
    sa=sa.concat(ea.steps);sb=sb.concat(eb.steps);Ta=ea.T;Tb=eb.T;
  }
  if(key(Ta)!==key(Tb))return null;
  const Ls=[{e:str(L),law:'given'},...sa],Rs=[{e:str(R)},...sb];
  let best=null;
  Ls.forEach((x,i)=>Rs.forEach((y,j)=>{if(x.e===y.e&&(!best||i+j<best[0]+best[1]))best=[i,j];}));
  if(!best)return null;
  const seq=Ls.slice(0,best[0]+1);
  for(let k=best[1]-1;k>=0;k--)seq.push({e:Rs[k].e,law:Rs[k+1].law,x:Rs[k+1].x,rev:true});
  return seq;
}
const LAWS={
  given:['Given: left expression',''],
  xor:['Exclusive-or definition','A ⊕ B ≡ (A ∨ B) ∧ ¬(A ∧ B)'],
  bicond:['Biconditional law','A ↔ B ≡ (A → B) ∧ (B → A)'],
  impl:['Implication law','A → B ≡ ¬A ∨ B'],
  dneg:['Double negation law','¬¬A ≡ A'],
  demorgan:['De Morgan’s law','¬(A ∧ B) ≡ ¬A ∨ ¬B and ¬(A ∨ B) ≡ ¬A ∧ ¬B'],
  negconst:['Negation of constants','¬T ≡ F and ¬F ≡ T'],
  ident:['Identity law','A ∧ T ≡ A and A ∨ F ≡ A'],
  dom:['Domination law','A ∨ T ≡ T and A ∧ F ≡ F'],
  distrib:['Distributive law','A ∧ (B ∨ C) ≡ (A ∧ B) ∨ (A ∧ C)'],
  idem:['Idempotent law','A ∧ A ≡ A'],
  idem2:['Idempotent law','A ∨ A ≡ A'],
  compl:['Complement and identity laws','A ∧ ¬A ≡ F, then F ∨ B ≡ B'],
  absorb:['Absorption law','A ∨ (A ∧ B) ≡ A'],
  comm:['Commutative and associative laws','reorder the operands'],
  expand:['Identity, complement and distributive laws','A ≡ A ∧ (x ∨ ¬x) ≡ (A ∧ x) ∨ (A ∧ ¬x)']
};

/* ---------- Keypad ---------- */
function ins(i,t){const s=i.selectionStart??i.value.length,e=i.selectionEnd??s;i.value=i.value.slice(0,s)+t+i.value.slice(e);i.selectionStart=i.selectionEnd=s+t.length;}
function back(i){const s=i.selectionStart,e=i.selectionEnd;
  if(s!==e){i.value=i.value.slice(0,s)+i.value.slice(e);i.selectionStart=i.selectionEnd=s;}
  else if(s>0){i.value=i.value.slice(0,s-1)+i.value.slice(s);i.selectionStart=i.selectionEnd=s-1;}}
function keypad(el,getIn){
  el.innerHTML='';
  const mk=(k,c)=>{
    const b=document.createElement('button');b.type='button';b.textContent=k;
    b.className='key '+(c||(VARS.includes(k)?'v':''));
    b.setAttribute('aria-label',{'¬':'NOT','∧':'AND','∨':'OR','⊕':'XOR','→':'implies','↔':'if and only if'}[k]||k);
    b.onmousedown=e=>e.preventDefault();
    b.onclick=()=>{const i=getIn();i.focus();
      if(k==='⌫')back(i);else if(k==='Clear')i.value='';else ins(i,k);
      i.dispatchEvent(new Event('input'));};
    b.style.setProperty('--i',el.children.length);el.appendChild(b);};
  [...VARS.slice(0,N),'T','F','¬','∧','∨','⊕','→','↔','(',')'].forEach(k=>mk(k));
  mk('⌫','fn');mk('Clear','fn');
}
function liveNorm(i){i.addEventListener('input',()=>{
  const v=norm(i.value);
  if(v!==i.value){const p=i.selectionStart-(i.value.length-v.length);i.value=v;i.setSelectionRange(p,p);}});}

/* ---------- Global state / UI ---------- */
function setN(n){
  N=n;
  const tt=$('#tt');tt.classList.add('enter');clearTimeout(setN.t);setN.t=setTimeout(()=>tt.classList.remove('enter'),1300);
  cols=cols.filter(c=>[...varsOf(c.ast)].every(v=>VARS.indexOf(v)<N));
  $('#nSeg').innerHTML=[1,2,3,4].map(k=>`<button class="${k===N?'on':''}" data-n="${k}" aria-pressed="${k===N}">${k}</button>`).join('');
  $('#chips').innerHTML=VARS.slice(0,N).map(v=>`<span class="chip">${v}</span>`).join('');
  renderTT();keypad($('#kp1'),()=>$('#bIn'));keypad($('#kp2'),()=>act);
}
$('#nSeg').onclick=e=>{const b=e.target.closest('button');if(b)setN(+b.dataset.n);};
document.querySelectorAll('.tab').forEach(b=>b.onclick=()=>{
  document.querySelectorAll('.tab').forEach(x=>x.classList.toggle('on',x===b));
  ['t1','t2'].forEach(id=>$('#'+id).hidden=id!==b.dataset.t);});

function renderTT(){
  const vs=VARS.slice(0,N),cell=(v,p)=>`<td class="${v?'T':'F'}${p?' pop':''}">${v?'T':'F'}</td>`;
  let h='<table><thead><tr>'+vs.map(v=>`<th><i>${v}</i></th>`).join('')+
    cols.map((c,i)=>`<th class="ex${i===fresh?' pop':''}">${esc(c.s)}<button class="x" data-i="${i}" aria-label="Remove column" title="Remove column">×</button></th>`).join('')+'</tr></thead><tbody>';
  rows(vs).forEach((e,ri)=>{h+=`<tr style="--i:${ri}">`+vs.map(v=>cell(e[v])).join('')+cols.map((c,ci)=>cell(ev(c.ast,e),ci===fresh)).join('')+'</tr>';});
  $('#tt').innerHTML=h+'</tbody></table>';
}
$('#tt').onclick=e=>{const b=e.target.closest('.x');if(b){cols.splice(+b.dataset.i,1);renderTT();}};
const bIn=$('#bIn');liveNorm(bIn);
$('#addCol').onclick=()=>{$('#builder').hidden=false;bIn.focus();$('#builder').scrollIntoView({behavior:'smooth',block:'nearest'});};
$('#bCancel').onclick=()=>{$('#builder').hidden=true;bIn.value='';$('#bErr').textContent='';};
$('#clrCols').onclick=()=>{cols=[];renderTT();};
function addCol(){
  try{const ast=parse(bIn.value,N);cols.push({s:str(ast),ast});fresh=cols.length-1;renderTT();fresh=-1;bIn.value='';$('#bErr').textContent='';}
  catch(e){$('#bErr').textContent=e.message;}
}
$('#bOk').onclick=addCol;
bIn.addEventListener('keydown',e=>{if(e.key==='Enter')addCol();});
bIn.addEventListener('input',()=>$('#bErr').textContent='');

/* ---------- Tab 2 ---------- */
const lIn=$('#lIn'),rIn=$('#rIn');act=lIn;
[lIn,rIn].forEach(i=>{liveNorm(i);i.addEventListener('focus',()=>act=i);i.addEventListener('keydown',e=>{if(e.key==='Enter')check();});});
$('#clr2').onclick=()=>{lIn.value=rIn.value='';$('#out').innerHTML='';lIn.focus();};
const EXS=[['¬(p∧q)','¬p∨¬q','De Morgan'],['p→q','¬q→¬p','Contrapositive'],['p↔q','(p→q)∧(q→p)','Biconditional'],['p∧(q∨r)','(p∧q)∨(p∧r)','Distributive'],['p∨(p∧q)','p','Absorption'],['p→(q→r)','(p∧q)→r','Exportation'],['p⊕q','(p∨q)∧¬(p∧q)','XOR'],['p→q','q→p','Converse (not equal)']];
$('#exs').innerHTML=EXS.map((x,i)=>`<button data-i="${i}">${x[2]}</button>`).join('');
$('#exs').onclick=e=>{const b=e.target.closest('button');if(!b)return;
  const x=EXS[b.dataset.i],need=Math.max(...[...(x[0]+x[1]).matchAll(/[pqrs]/g)].map(m=>VARS.indexOf(m[0])+1));
  if(need>N)setN(need);lIn.value=x[0];rIn.value=x[1];check();};
$('#chk').onclick=check;

function operationCols(ast,side){
  const cols=[],seen=new Set();
  function visit(n){
    if(n.a)visit(n.a);if(n.b)visit(n.b);
    if(n.t==='var'||n.t==='const')return;
    const text=str(n);
    if(!seen.has(text)){seen.add(text);cols.push({label:text,ast:n,side,final:n===ast});}
  }
  visit(ast);return cols;
}
function tbl(vs,rs,L,R){
  const leftOperations=operationCols(L,'left');
  const rightOperations=operationCols(R,'right');
  const cols=[...leftOperations,...rightOperations];
  const c=(v,role)=>`<td class="${v?'T':'F'} ${role||''}">${v?'T':'F'}</td>`;
  const head=vs.map(v=>`<th class="input-col"><i>${v}</i></th>`).join('')+
    cols.map(x=>`<th class="${x.final?'last-step-col':'step-col'}">${esc(x.label)}</th>`).join('')+
    '<th class="final-col">Left</th><th class="final-col">Right</th>';
  const body=rs.map((x,i)=>{const mismatch=x.l!==x.r;
    return `<tr class="${mismatch?'bad':''}" style="--i:${i}"${mismatch?' aria-label="Mismatch at row '+(i+1)+'"':''}>`+
      vs.map(v=>c(x.e[v],'input')).join('')+
      cols.map(col=>c(ev(col.ast,x.e),'step-result')).join('')+
      c(x.l,'left-result')+c(x.r,'right-result')+'</tr>';}).join('');
  return `<div class="scroll"><table aria-label="Truth table with intermediate operations"><thead><tr>${head}</tr></thead><tbody>${body}</tbody></table></div>`;
}
function check(){
  const out=$('#out'),fail=m=>out.innerHTML=`<div class="errbox" role="alert">${esc(m)}</div>`;
  let L,R;
  try{L=parse(lIn.value,N);}catch(e){return fail('Left expression: '+e.message);}
  try{R=parse(rIn.value,N);}catch(e){return fail('Right expression: '+e.message);}
  const vs=[...new Set([...varsOf(L),...varsOf(R)])].sort();
  const rs=rows(vs).map(e=>({e,l:ev(L,e),r:ev(R,e)})),bad=rs.filter(x=>x.l!==x.r);
  const head=`<p class="eq">${esc(str(L))} &nbsp;${bad.length?'≢':'≡'}&nbsp; ${esc(str(R))}</p>`;
  if(bad.length){
    const f=bad[0],tv=v=>f.e[v]?'T':'F';
    const mismatchRows=bad.map(x=>vs.length?vs.map(v=>`${v}=${x.e[v]?'T':'F'}`).join(', '):'No propositions').join(' · ');
    out.innerHTML=`<div class="no"><div class="badge">✗</div><h3>Not equivalent</h3>${head}</div>
    <div class="card"><h3>Counterexample</h3>
    <p>${vs.length?vs.map(v=>`<b><i>${v}</i> = ${tv(v)}</b>`).join(', '):'With no propositions'}: the left side is <b>${f.l?'T':'F'}</b> but the right side is <b>${f.r?'T':'F'}</b>.</p>
    <h4>Full truth table: ${bad.length} of ${rs.length} rows differ</h4>
    <p class="hint"><b>Mismatch rows:</b> ${esc(mismatchRows)}</p>${tbl(vs,rs,L,R)}</div>`;
    return;
  }
  const seq=prove(L,R);
  let proof;
  if(!seq)proof='<p>The truth table confirms the equivalence, but no step-by-step proof could be derived automatically.</p>';
  else if(seq.length===1)proof='<p>Both sides are already the same expression.</p>';
  else proof='<ol class="proof">'+seq.map((s,i)=>{
    const [n,f]=LAWS[s.law],fm=s.law==='expand'?f.replace(/x/g,s.x):f;
    return `<li><div class="e">${i?'≡ ':''}${esc(s.e)}${i===seq.length-1?' &nbsp;<span class="rv">right expression</span>':''}</div>
    <div class="law">${s.rev?'<span class="rv">↺ read in reverse</span>':''}<b>${n}</b>${fm?` <i>${esc(fm)}</i>`:''}</div></li>`;}).join('')+'</ol>';
  out.innerHTML=`<div class="ok"><div class="badge">✓</div><h3>Logically equivalent</h3>${head}<div class="law" style="color:#1A1A1A">Verified on all ${rs.length} truth-table rows.</div></div>
  <div class="card"><h3>Full truth table: all ${rs.length} rows match</h3>${tbl(vs,rs,L,R)}</div>
  <div class="card"><h3>Step-by-step proof</h3>${proof}</div>`;
}
new MutationObserver(()=>{
  const o=$('#out');
  o.querySelectorAll('.proof li').forEach((li,i)=>li.style.setProperty('--i',i));
  const ok=o.querySelector('.ok');
  if(ok&&!ok.querySelector('.sp'))for(let i=0;i<16;i++){
    const s=document.createElement('i');s.className='sp';
    s.style.cssText=`--x:${(Math.random()*2-1)*170}px;--y:${(Math.random()*2-1)*80}px;--d:${Math.random()*.5}s`;
    ok.appendChild(s);}
}).observe($('#out'),{childList:true});
for(let i=0;i<12;i++){
  const s=document.createElement('span');s.className='sym';
  s.textContent='∧∨¬→↔≡∀∃'[Math.floor(Math.random()*8)];
  s.style.cssText=`left:${Math.random()*100}%;font-size:${18+Math.random()*28}px;animation-duration:${18+Math.random()*18}s;animation-delay:-${Math.random()*30}s`;
  document.body.appendChild(s);}
setN(3);
