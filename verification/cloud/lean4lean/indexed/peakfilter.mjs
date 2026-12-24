// Adaptive total-collapse tests with one public marker output.
// The decision functions below see only numerical oracle answers.
// The independent comparator evaluates the syntax on each support.
import assert from 'node:assert/strict'

const range=n => Array.from({length:n},(_,i)=>i)
const cst=a=>['c',a], par=i=>['p',i], succ=x=>['s',x]
const max=(x,y)=>['m',x,y], imax=(x,y)=>['i',x,y]
const join=xs=>xs.reduce(max,cst(0))
const gate=(xs,z)=>xs.reduce(imax,z)
const price=xs=>{
  const peak=join(xs)
  return imax(succ(xs.reduce((x,y)=>max(x,imax(succ(x),y)),peak)),peak)
}
function read([op,a,b],xs) {
  if (op==='p') return xs[a]
  if (op==='c') return a
  if (op==='s') return 1+read(a,xs)
  const right=read(b,xs)
  return op==='i' && !right ? 0 : Math.max(read(a,xs),right)
}

// Profile [base, q0, ..., q(U-1)] denotes the maximum of base
// and x_i+q_i-1 for the indices whose charge q_i is positive.
// Here base is the value on the Boolean support.
function profile([op,a,b],bits) {
  if (op==='c') return [a,...bits.map(()=>0)]
  if (op==='p') return [bits[a],...bits.map((x,i)=>a===i ? x : 0)]
  if (op==='s') return profile(a,bits).map((x,i)=>!i || x ? 1+x : 0)
  const r=profile(b,bits)
  if (op==='i' && !r[0]) return r
  return profile(a,bits).map((x,i)=>Math.max(x,r[i]))
}

function count(h,k) {
  const a=2**h-1, b=2**k-1, U=h+k+1
  const A=a*b+h*(a-1)*b+k*(b+1)*a+h*(2**(h-1)-1)
  const P=U*2**(U-1)-(h+2)*2**(h-1)
  return {A,P,restricted:P+1-(U+1)*2**(U-2)}
}

function split(h,k) {
  const U=h+k+1, d=U-1, b=U+1, c=b+1
  const {A,P,restricted}=count(h,k)
  const slots=range(U), markers=range(h), outside=range(k).map(i=>h+i)
  const unit=i=>slots.map(j=>Number(i===j))
  const p=slots.map(i=>Number(i<h))
  const line=(ys,n)=>ys.slice(0,d).concat(n)
  const pulse=line(p,c+1), high=[pulse], low=[]
  const supports=range(2**U).map(w=>{
    const xs=slots.map(i=>(w>>i)&1)
    const full=markers.every(i=>xs[i]), on=outside.some(i=>xs[i])
    const active=slots.filter(i=>xs[i] && (on || i<h))
    const rate=active.length+2
    if (on || !xs[d]) {
      for (const i of active) {
        const win=xs.slice()
        win[i]=c-active.length
        high.push(win)
        if (!full) {
          const along=win.slice()
          --along[i]
          low.push(along)
        }
      }
    }
    const out=[Math.max(b,full ? c : 0,rate),
      ...slots.map(i=>active.includes(i) ? rate : Number(i===d && full && xs[d]))]
    return {xs,out}
  })
  assert.equal(low.length,A)
  assert.equal(high.length,P+1)
  const pruned=outside.map(i=>high.filter(x=>!x[i]))
  for (const batch of pruned) {
    assert.equal(batch.length,restricted)
    assert.ok(batch.includes(pulse))
    assert.ok(batch.length+(h===1 ? 1 : k)<=A)
  }

  // SignalRouteFast with no separate origin question. In either
  // branch a successful witness implies an input zero somewhere.
  function route(ask,cap) {
    if (ask(unit(d))) {
      for (let i=0;i<d;i++) if (!ask(unit(i))) return 'axis'
      return null
    }
    const limit=cap ?? ask(range(U).fill(1))
    for (const i of markers) if (!ask(unit(i))) return 'axis'
    for (const i of outside) if (ask(line(unit(i),limit+1))<=limit) return i
    return ask(line(p,limit+1))<=limit ? 'full' : null
  }

  // The first procedure only retains a Boolean from the escape
  // phase. The second retains which axis or line supplied the answer.
  function decide(f,retain) {
    let used=0
    const ask=xs=>{ ++used;return f(xs) }
    const witness=route(ask)
    assert.ok(used<=h+k+3)
    function done(path,answer) {
      const cost=A+h+k+4+(!retain && h===1 ? Math.max(0,k-1) : 0)
      assert.ok(used<=cost)
      return {path,answer,used,cost}
    }
    if (witness===null) return done('blocked',false)
    if (ask(p)>b) return done('low',low.some(x=>ask(x)<=b))
    if (retain && typeof witness==='string') return done('direct',true)
    for (const i of retain ? [witness] : outside) {
      if (ask(unit(i))>c)
        return done('filter',pruned[i-h].some(x=>ask(x)<=c))
    }
    return done('direct',true)
  }

  // Read the marker point first. In the heavy case the low batch
  // dominates all side bases, so its answers supply the ceiling.
  // In the light case a side witness leaves the full line unqueried.
  function fused(f) {
    let used=0
    const ask=x=>{ ++used; return f(x) }
    function finish(answer) {
      const cost=A+h+k+3
      assert.ok(used<=cost)
      return {answer,used,cost}
    }
    const start=ask(p)
    if (U===2) {
      // No outside or ordinary probe. With one marker, a free
      // marker axis suffices. Otherwise the full line must be free.
      if (start>b) return finish(false)
      return finish(!start || (ask(line(p,c+1))<=c && !ask(unit(-1))))
    }
    if (start>b) {
      const replies=low.map(ask)
      if (!replies.some(y=>y<=b)) return finish(false)
      const ceiling=replies.reduce((a,y)=>Math.max(a,y),start)
      return finish(route(ask,ceiling)!==null)
    }
    const witness=route(ask)
    if (witness===null) return finish(false)
    if (typeof witness==='string') return finish(true)
    assert.ok(used<=1+h+k+2)
    if (ask(unit(witness))<=c) return finish(true)
    return finish(pruned[witness-h].some(xs=>ask(xs)<=c))
  }

  // A further variation reuses the singleton low probes. Every
  // nonsignal axis occurs as a raised singleton except when h=1
  // and p already is that axis. A level's zero test depends only
  // on the support, so no second reading is needed there.
  const isolated=low.filter(x=>x.filter(Boolean).length===1 && !x[d])
  if (h===1) isolated.push(p)
  assert.equal(isolated.length,d)
  for (let i=0;i<d;i++) assert.ok(isolated.some(x=>x[i]>0))
  function reuse(f) {
    let used=0
    const ask=x=>{ ++used;return f(x) }
    function done(answer) {
      assert.ok(used<=A+k+3)
      return {answer,used}
    }
    if (U===2) return done(ask([1,4])<4 ? !ask(unit(-1)) : !ask(p))
    const start=ask(p)
    if (start>b) {
      const replies=new Map(low.map(x=>[x,ask(x)]))
      if (![...replies.values()].some(y=>y<=b)) return done(false)
      replies.set(p,start)
      if (isolated.some(x=>!replies.get(x))) return done(true)
      if (ask(unit(d))) return done(false)
      const cap=[...replies.values()].reduce((a,x)=>Math.max(a,x))
      for (const i of outside) if (ask(line(unit(i),cap+1))<=cap) return done(true)
      return done(ask(line(p,cap+1))<=cap)
    }
    // In the light branch an already free nonsignal axis or a
    // free full line supplies all higher cuts.
    if (h===1 && !start) return done(true)
    const paid=ask(unit(d))
    if (h>1 && markers.some(i=>!ask(unit(i)))) return done(true)
    if (paid) return done(outside.some(i=>!ask(unit(i))))
    if (!k) return done(ask(line(p,start+1))<=start)
    const cap=ask(range(U).fill(1))
    for (const i of outside) if (ask(line(unit(i),cap+1))<=cap)
      return done(ask(unit(i))<=c || pruned[i-h].some(x=>ask(x)<=c))
    return done(ask(line(p,cap+1))<=cap)
  }

  function compare(u) {
    let escape=false
    const spans=[]
    for (const {xs,out} of supports) {
      const q=profile(u,xs)
      let persistent=false
      for (let i=1;i<=U;i++) {
        if (out[i]>q[i]) persistent=true
        if (out[i] && !q[i]) escape=true
      }
      spans.push([q[0],persistent ? Infinity : out[0]])
    }
    // Merge all crossing intervals, independently of the two-cut rule.
    let limit=0
    for (const [start,end] of spans.sort((a,b)=>a[0]-b[0])) {
      if (start>limit) break
      limit=Math.max(limit,end)
    }
    return {escape,limit,answer:escape && limit===Infinity}
  }
  return {h,k,U,d,b,c,p,pulse,high,low,unit,line,pruned,markers,outside,
          route,decide,fused,reuse,compare}
}

const stats={splits:0,syntax:0,random:0,controls:0,total:0,escapeOnly:0,
  numericOnly:0,blocked:0,direct:0,low:0,filter:0,filteredYes:0,
  retainedFilter:0,fullCost:0,extra:0,sharp:0,fusedFull:0,reuseFull:0}
function verify(m,u,kind='controls') {
  ++stats[kind]
  const f=x=>read(u,x)
  const {escape,limit,answer}=m.compare(u)
  const plain=m.decide(f,false), retained=m.decide(f,true)
  const combined=m.fused(f)
  assert.equal(combined.answer,answer)
  const reduced=m.reuse(f)
  assert.equal(reduced.answer,answer)
  if (reduced.used===m.low.length+m.k+3) ++stats.reuseFull
  if (combined.used===combined.cost) ++stats.fusedFull
  assert.equal(plain.answer,answer)
  assert.equal(retained.answer,answer)
  assert.equal(plain.path!=='blocked',!f(m.unit(-1)) && escape)
  ++stats[plain.path]
  if (plain.path==='filter' && answer) ++stats.filteredYes
  if (retained.path==='filter') ++stats.retainedFilter
  if (plain.used===plain.cost) ++stats.fullCost
  if (plain.used>retained.cost) ++stats.extra
  if (answer) ++stats.total
  else if (escape) ++stats.escapeOnly
  else if (limit===Infinity) ++stats.numericOnly
  return {plain,retained,escape,limit,answer}
}

function controls(m) {
  const {h,k,U,d,b,c,p,pulse,high,low,unit,line,pruned,markers,outside}=m
  const M=markers.map(par), O=outside.map(par), t=par(d)
  const all=range(U).map(par)
  const R=price(all), L=price(M), D=max(imax(R,join(O)),L)
  const r=max(D,gate(M,cst(c))), q=max(D,gate(M,t))
  const heavy=verify(m,r)
  assert.equal(heavy.limit,b)
  assert.ok(heavy.escape && !heavy.answer)
  assert.equal(heavy.plain.path,'low')
  assert.equal(heavy.retained.used,heavy.retained.cost)
  ++stats.sharp
  // One smaller floor: p alone witnesses b. Treating equality
  // as a heavy reading would wrongly reject.
  const boundary=max(D,gate(M,cst(b)))
  assert.equal(read(boundary,p),b)
  assert.ok(low.every(xs=>read(boundary,xs)>b))
  assert.ok(verify(m,boundary).answer)
  assert.equal(verify(m,q).limit,c)
  assert.equal(verify(m,max(cst(1),D)).limit,0)
  assert.ok(!verify(m,join(all)).answer)
  assert.ok(verify(m,D).answer)
  // A positive signal singleton need not mean a positive origin.
  // It forbids signal escape but leaves free nonsignal axes.
  assert.ok(verify(m,t).answer)
  assert.ok(!verify(m,max(cst(1),t)).answer)
  if (low.length) assert.ok(verify(m,gate(M,cst(c))).answer)
  if (U>2) {
    // Hidden full-line charge. The zero test, all side lines and
    // the final line are needed on these particular reuse paths.
    const H=100003
    const free=join([join(all.slice(0,d)),imax(t,join(O)),gate(M,cst(H))])
    const charged=max(free,gate(M,t))
    for (const xs of [p,...low,...high,line(p,H)]) assert.equal(read(free,xs),read(charged,xs))
    assert.ok(verify(m,free).answer)
    const no=verify(m,charged)
    assert.ok(no.limit===Infinity && !no.answer)
    for (const u of [free,charged])
      assert.equal(m.reuse(xs=>read(u,xs)).used,low.length+k+3)
  }
  if (!k) return

  // No high crossing, despite both escape and the first hit.
  // Make just the last side line free but expensive. Deleting its
  // signal charge is invisible on all high probes not using it.
  const j=outside.at(-1), rest=join(O.slice(0,-1))
  const outsideCost=imax(R,rest), wire=gate(M,t)
  const block=(n,local=L,signal=wire)=>
    join([outsideCost,local,signal,imax(cst(n),par(j))])
  const costly=verify(m,block(c+1))
  assert.equal(costly.limit,c)
  assert.ok(costly.escape && !costly.answer)
  assert.equal(costly.plain.path,'filter')
  assert.equal(costly.retained.path,'filter')
  assert.equal(costly.plain.used-costly.retained.used,k-1)
  // At exactly c the free side gives a crossing. Filtering at >=c
  // instead of >c would remove all these witnesses.
  const at=block(c)
  assert.equal(read(at,unit(j)),c)
  assert.ok(verify(m,at).answer)
  assert.ok(pruned.at(-1).every(x=>read(at,x)>c))
  // Keeping only the pulse or only the winners is insufficient.
  const winner=block(c+1,join(M)), pulseOnly=block(c+1,L,cst(0))
  assert.ok(verify(m,winner).answer && read(winner,pulse)>c)
  assert.ok(verify(m,pulseOnly).answer)
  assert.deepEqual(high.filter(x=>read(pulseOnly,x)<=c),[pulse])
}

let seed=0x61726e65
function random(n) {
  seed=(Math.imul(seed,1664525)+1013904223)>>>0
  return Math.floor(seed*n/2**32)
}

function generate(n,d) {
  if (!d || !random(4)) return random(3) ? par(random(n)) : cst(random(1000))
  const l=generate(n,d-1)
  const op=random(5)
  if (!op) return succ(l)
  return (op<3 ? imax : max)(l,generate(n,d-1))
}

function trees(U,size) {
  const terms=[[],[cst(0),...range(U).map(par)]]
  for (let i=2;i<=size;i++) {
    const row=terms[i-1].map(succ)
    for (let j=1;j<i-1;j++) {
      for (const x of terms[j]) for (const y of terms[i-1-j])
        row.push(max(x,y),imax(x,y))
    }
    terms.push(row)
  }
  return terms.flat()
}

for (let U=2;U<=7;U++) for (let h=1;h<U;h++) {
  ++stats.splits
  const m=split(h,U-h-1)
  controls(m)
  if (U<=3) for (const u of trees(U,7)) verify(m,u,'syntax')
  for (let i=0;i<160;i++) {
    const x=generate(U,5)
    verify(m,x,'random')
    verify(m,imax(x,par(random(U))),'random')
    // Increase the chance of observing the expensive branches by
    // charging all nonsignal axes and a random subset of signal lines.
    const lines=m.outside.filter(()=>random(2)).map(j=>imax(par(m.d),par(j)))
    if (random(2)) lines.push(gate(m.markers.map(par),par(m.d)))
    const delayed=imax(cst(random(2*m.c+1)),par(random(m.d)))
    verify(m,join([join(range(m.d).map(par)),...lines,delayed]),'random')
  }
}
console.log(stats)

// Separate exact-integer sweep. No truth-table enumeration at
// these arities. Check both the batch count and the overheads.
let splits=0, filtered=0
for (let U=2n;U<=513n;U++) for (let h=1n;h<U;h++) {
  const k=U-h-1n, a=2n**h-1n, b=2n**k-1n
  const A=a*b+h*(a-1n)*b+k*(b+1n)*a+h*(2n**(h-1n)-1n)
  const P=U*2n**(U-1n)-(h+2n)*2n**(h-1n)
  ++splits
  if (!k) {
    if (h>=2n) assert.ok(h<=A)
    continue
  }
  const restricted=P+1n-(U+1n)*2n**(U-2n)
  // Equivalent to retaining a smaller high batch with k-1 outsiders.
  assert.equal(restricted,(U-1n)*2n**(U-2n)-(h+2n)*2n**(h-1n)+1n)
  if (h===1n) assert.equal(restricted,A-1n)
  else {
    assert.ok(restricted+k<=A)
    assert.ok(restricted+h+1n<=A)
  }
  if (U===17n && h===9n)
    console.log({A,P,restricted,plain:A+h+k+4n,reuse:A+k+3n})
  ++filtered
}
console.log({splits,filtered})
if (process.argv.includes('--check')) {
  assert.equal(splits,131328)
  assert.equal(filtered,130816)
  assert.deepEqual(stats,{
    splits:21,syntax:52707,random:10080,controls:288,
    total:33631,escapeOnly:22738,numericOnly:3766,
    blocked:29356,direct:30376,low:2100,filter:1243,
    filteredYes:1228,retainedFilter:239,fullCost:902,extra:3,
    sharp:21,fusedFull:706,reuseFull:2004
  })
}
