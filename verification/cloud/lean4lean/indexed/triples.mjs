// Adaptive total-collapse experiment for h,k > 0 with public marker output.
// node triples.mjs --check
// The charged procedure gets only an evaluation callback. The comparator
// scans concrete valuations independently. These are finite tests.
import assert from 'node:assert/strict'

const range=n=>Array.from({length:n},(_,i)=>i)
const im=(a,b)=>b===0 ? 0 : Math.max(a,b)
const key=x=>x.join(',')

function split(h,k) {
  const d=h+k, U=d+1, b=U+1, c=b+1
  const slots=range(U), markers=range(h), outside=range(k).map(i=>h+i)
  const unit=(i,n=1)=>slots.map(j=>i===j ? n : 0)
  const point=slots.map(i=>Number(i<h))
  const line=(x,t)=>x.slice(0,d).concat(t)
  const pulse=line(point,c+1)
  const a=2**h-1, z=2**k-1
  const A=a*z+h*(a-1)*z+k*(z+1)*a+h*(2**(h-1)-1)
  const P=U*2**(U-1)-(h+2)*2**(h-1), R=P+1-(U+1)*2**(U-2)
  const supports=range(2**U).map(n=>slots.map(i=>(n>>i)&1))

  function batch(n) {
    const rows=[]
    for (const x of supports) {
      if (n===b && markers.every(i=>x[i])) continue
      if (x[d] && !outside.some(i=>x[i])) continue
      const active=slots.filter(i=>x[i])
      for (const i of active) {
        const row=x.slice()
        row[i]=n-active.length
        rows.push(row)
      }
    }
    const D=n-2
    const blocks=outside.map(j=>({
      j, anchor:unit(j,D+1), side:line(unit(j,D),1), signal:line(unit(j),D)
    }))
    const rest=new Map(rows.map(x=>[key(x),x]))
    assert.equal(rest.size,n===b ? A : P)
    for (const {anchor,side,signal} of blocks)
      for (const x of [anchor,side,signal]) assert.ok(rest.delete(key(x)))
    return {n,D,rows,blocks,rest:[...rest.values()]}
  }
  const low=batch(b), high=batch(c)
  const keep=outside.map(i=>[pulse,...high.rest.filter(x=>!x[i])])
  for (const xs of keep) {
    assert.equal(xs.length+3*(k-1),R)
    assert.ok(xs.length+k-1<=A+1-2*k)
  }

  // Always read every member of a selected batch, counting even repeats.
  // Vary offset only for the deliberate threshold errors below.
  function decide(evaluate,offset=2) {
    let used=0
    const ask=x=>{++used;return evaluate(x)}
    function finish(path,answer) {
      assert.ok(used<=A+3)
      return {path,used,answer}
    }
    function gather({blocks,D}) {
      return blocks.map(({j,anchor,side,signal})=>{
        const r=ask(anchor), q=Math.max(D,r)+1
        const v=ask(line(unit(j),q))
        return {j,r,v,free:v<q,choice:v<=q+offset ? signal : side}
      })
    }
    function complete(book,rows) {
      const answers=rows.map(ask)
      for (const {r,choice} of book) answers.push(r,ask(choice))
      return answers
    }
    const m=ask(point)
    if (m>b) {
      const origin=ask(unit(-1)), top=ask(line(point,m+1))
      const book=gather(low)
      const replies=complete(book,low.rest)
      assert.equal(used,A+3)
      // Every row used here has a positive nonsignal coordinate.
      const free=replies.includes(0) || book.some(s=>s.free) || top<=m
      return finish('heavy',origin===0 && replies.some(r=>r<=b) && free)
    }
    if (ask(unit(d))>0)
      return finish('signal',range(d).map(i=>ask(unit(i))).includes(0))
    const book=gather(high)
    const first=book.find(s=>s.free)
    if (!first) {
      const axes=markers.map(i=>ask(unit(i))), top=ask(line(point,c))
      return finish('top',axes.includes(0) || top<=b)
    }
    if (first.v<=c) return finish('cheap',true)
    // The expensive outside slot forbids a hit on every row using
    // it. Reuse all other anchor and ray answers from the same book.
    const replies=complete(book.filter(s=>s!==first),keep[first.j-h])
    assert.equal(used,R+4)
    return finish('filter',replies.some(r=>r<=c))
  }

  // Separate experiment with a public successor-depth upper bound.
  // One fixed ray height suffices for both cuts. If all outside lines
  // are charged, the top ray also returns the marker price when free.
  function bounded(evaluate,bound) {
    let used=0
    const ask=x=>{++used;return evaluate(x)}
    const finish=(path,answer)=>{
      assert.ok(used<=A+2)
      return {path,used,answer}
    }
    const q=1+Math.max(U,bound+1)
    const rays=outside.map(j=>ask(line(unit(j),q)))
    const first=rays.findIndex(v=>v<q)
    const m=ask(first<0 ? line(point,q) : point)
    if (first<0 && m>=q)
      return finish('axes',range(d).map(i=>ask(unit(i))).includes(0))
    if (ask(unit(-1))!==0) return finish('origin',false)

    // Now a line is free, and m is the price at the marker point.
    // Omit the expensive side only in the retained high batch.
    function hit(batch,skip) {
      const values=(skip<0 ? batch.rest : keep[skip]).map(ask)
      batch.blocks.forEach(({anchor,side,signal},i)=>{
        if (i!==skip) values.push(ask(anchor),ask(rays[i]<=q+2 ? signal : side))
      })
      assert.equal(values.length,(skip<0 ? A : R+1)-k)
      assert.ok(values.length<=A-k)
      return values.some(y=>y<=batch.n)
    }
    if (m>b) return finish('low',hit(low,-1))
    if (first<0 || rays[first]<=c) return finish('direct',true)
    return finish('filter',hit(high,first))
  }

  // Independent direct evaluation of the public level on concrete rows.
  // Scan every support with every positive coordinate in turn raised to
  // heights 2..c+1. Also try one tall peak above u(1,...,1)+c for escape.
  // No access to winners, blocks, line tests, or the observer transcript.
  function price(xs) {
    const n=xs.filter(Boolean).length
    return n ? Math.max(...xs)+n+1 : 0
  }
  function output(x) {
    const M=x.slice(0,h), o=Math.max(...x.slice(h,d))
    return Math.max(b,price(M),im(price(x),o),M.reduce(im,c),M.reduce(im,x[d]))
  }
  const lo=[], hi=[], tall=[]
  for (const bits of supports) {
    function add(x) {
      const v=output(x)
      if (v>b) lo.push(x)
      if (v>c) hi.push(x)
    }
    add(bits)
    for (const j of slots) if (bits[j]) {
      for (let a=2;a<=c+1;a++) {
        const x=bits.slice()
        x[j]=a
        add(x)
      }
      tall.push({bits,j})
    }
  }
  function oracle(u) {
    const H=u(slots.map(()=>1))+c+1
    const zero=u(unit(-1))===0
    const lower=lo.some(x=>u(x)<=b)
    const upper=hi.some(x=>u(x)<=c)
    const escape=tall.some(({bits,j})=>{
      const x=bits.slice()
      x[j]=H
      return u(x)+c<output(x)
    })
    return {zero,lower,upper,escape,answer:zero && lower && upper && escape}
  }

  // In widths three and four also scan the Cartesian grid. Include
  // the same large value in each coordinate, allowing multiple tall
  // peaks. Accumulate *all* cut hits from 0 through c with a bit set.
  const Hgrid=2**20, grid=[]
  function extend(x) {
    if (x.length===U) {
      grid.push({x,v:output(x)})
      return
    }
    for (let j=0;j<=c+1;j++) extend([...x,j])
    extend([...x,Hgrid])
  }
  if (U<=4) extend([])
  function checkGrid(u,truth) {
    if (!grid.length) return
    assert.ok(Hgrid>u(slots.map(()=>1))+c)
    const full=(1<<(c+1))-1
    let hits=0, escape=false
    for (const {x,v} of grid) {
      const a=u(x), stop=Math.min(v,c+1)
      if (a<stop) hits|=(1<<stop)-(1<<a)
      if (a+c<v) escape=true
      if (hits===full && escape) break
    }
    assert.equal(Boolean(hits&1),truth.zero)
    assert.equal(Boolean(hits&(1<<b)),truth.lower)
    assert.equal(Boolean(hits&(1<<c)),truth.upper)
    assert.equal(escape,truth.escape)
    assert.equal(hits===full && escape,truth.answer)
    ++stats.grid
  }
  return {h,k,U,d,b,c,markers,outside,A,low,high,pulse,point,unit,decide,bounded,oracle,checkGrid}
}

// Scoped input levels as evaluation functions. Constants abbreviate
// repeated successor of zero. An increment shares the previous result
// of max(f,imax(succ(f),g)) in the support-price construction.
// Track successor depth in the generator. The bounded observer gets
// a numeric promise and an ordinary evaluation callback.
const depths=new WeakMap()
function track(depth,f) {
  depths.set(f,depth)
  return f
}
const depth=f=>depths.get(f)
const num=n=>track(n,()=>n), param=i=>track(0,x=>x[i])
const shift=(f,n)=>track(depth(f)+n,x=>f(x)+n), succ=f=>shift(f,1)
const max=(f,g)=>track(Math.max(depth(f),depth(g)),x=>Math.max(f(x),g(x)))
const imax=(f,g)=>track(Math.max(depth(f),depth(g)),x=>im(f(x),g(x)))
const join=terms=>terms.reduce(max,num(0)), gate=(ms,z)=>ms.reduce(imax,z)
function cost(xs) {
  const peak=join(xs)
  const increment=(f,g)=>track(Math.max(depth(f)+1,depth(g)),x=>{
    const n=f(x)
    return Math.max(n,im(n+1,g(x)))
  })
  return imax(succ(xs.reduce(increment,peak)),peak)
}
const stats={splits:0,grid:0,syntax:0,random:0,controls:0,total:0,escapeOnly:0,
  numericOnly:0,heavy:0,signal:0,top:0,cheap:0,filter:0,filteredYes:0,
  heavyFull:0,topFull:0,filterFull:0,wrongOffsets:0}

const known={cases:0,zeroDepth:0,shallow:0,boundary:0,axes:0,origin:0,direct:0,low:0,filter:0,
  lowFull:0,filterFull:0,underTop:0,underSide:0}
function checkBound(m,u,truth) {
  const D=depth(u)
  assert.ok(Number.isSafeInteger(D) && D>=0)
  const exact=m.bounded(x=>u(x),D)
  const loose=m.bounded(x=>u(x),D+1009)
  assert.equal(exact.answer,truth.answer)
  assert.deepEqual(loose,exact)
  ++known.cases
  if (!D) ++known.zeroDepth
  if (D<=m.U) {
    // At depth <= U, the marker point and the all-twos row
    // witness the two cuts regardless of escape or origin.
    assert.ok(u(m.point)<=m.b && u(range(m.U).fill(2))<=m.c)
    assert.ok(truth.lower && truth.upper)
    ++known.shallow
  }
  ++known[exact.path]
  if (exact.used===m.A+2) {
    assert.ok(['low','filter'].includes(exact.path))
    ++known[exact.path+'Full']
  }
}

// A one-step underestimate can hide the sole free line. Its base
// attains D+1, so q=D+1 loses the strict comparison on that line.
// Every nonsignal axis is positive in both controls.
function boundControls(m) {
  const {d,markers,outside}=m
  const D=100003, M=markers.map(param), O=outside.map(param)
  const t=param(d), axes=join(range(d).map(param))
  // At depth b=U+1 the lower hit can already fail. Replace the
  // reference's constant c by the first marker shifted by b.
  const floor=gate(M,shift(M[0],m.b))
  const blocker=join([cost(M),imax(cost(range(m.U).map(param)),join(O)),floor])
  assert.equal(depth(blocker),m.b)
  const ref=m.oracle(blocker)
  assert.ok(ref.zero && ref.escape && !ref.lower && ref.upper)
  assert.deepEqual(m.bounded(x=>blocker(x),m.b),{path:'low',used:m.A+2,answer:false})
  ++known.boundary
  const top=join([axes,imax(t,join(O)),gate(M,shift(M[0],D))])
  const side=join([axes,imax(t,join(O.slice(1))),gate(M,t),imax(shift(O[0],D),O[0])])
  for (const [u,path,counter] of [[top,'low','underTop'],[side,'filter','underSide']]) {
    assert.equal(depth(u),D)
    assert.ok(m.oracle(u).answer && m.decide(u).answer)
    const ok=m.bounded(x=>u(x),D), short=m.bounded(x=>u(x),D-1)
    assert.ok(ok.answer && ok.path===path)
    assert.ok(!short.answer && short.path==='axes')
    ++known[counter]
  }
}

function verify(m,u,kind='controls') {
  ++stats[kind]
  const truth=m.oracle(u), result=m.decide(u)
  m.checkGrid(u,truth)
  checkBound(m,u,truth)
  assert.equal(result.answer,truth.answer)
  const {answer,path,used}=result
  ++stats[path]
  if (used===m.A+3) {
    assert.ok(['heavy','top','filter'].includes(path))
    ++stats[path+'Full']
  }
  if (answer) ++stats.total
  else if (truth.escape) ++stats.escapeOnly
  else if (truth.zero && truth.lower && truth.upper) ++stats.numericOnly
  if (path==='filter' && answer) ++stats.filteredYes
  return {...result,...truth}
}

function controls(m) {
  const {h,k,U,d,b,c,markers,outside,A,low,high,pulse,point,unit}=m
  const all=range(U).map(param), M=markers.map(param), O=outside.map(param)
  const t=param(d), wire=gate(M,t)
  const L=cost(M), R=cost(all), D=max(L,imax(R,join(O)))
  const test=(u,path,answer)=>{
    const r=verify(m,u)
    assert.equal(r.path,path)
    assert.equal(r.answer,answer)
    return r
  }
  const ref=test(max(D,gate(M,num(c))),'heavy',false)
  assert.ok(ref.escape && !ref.lower && ref.upper && ref.used===A+3)
  const edge=max(D,gate(M,num(b)))
  assert.equal(edge(point),b)
  assert.ok(low.rows.every(x=>edge(x)>b))
  test(edge,'top',true)
  test(max(D,wire),'top',false)
  test(t,'signal',true)
  test(join(all),'signal',false)
  test(max(t,num(1)),'signal',false)

  // Only the last outside singleton is free. The heavy observer
  // must see the zero anchor despite the positive signal singleton.
  const freeAxis=join([join(all.filter((_,j)=>j!==d-1)),gate(M,num(c))])
  assert.equal(freeAxis(unit(d-1)),0)
  test(freeAxis,'heavy',true)

  // Hidden changes to origin and full-line escape. Compare every
  // ordinary winner before running the adaptive observer.
  const H=100003
  const free=join([join(all.slice(0,d)),imax(t,join(O)),gate(M,num(H))])
  const charged=max(free,wire), paid=max(free,num(1))
  const small=[point,pulse,...low.rows,...high.rows]
  assert.ok(small.every(x=>free(x)===charged(x) && free(x)===paid(x)))
  test(free,'heavy',true)
  assert.ok(!test(charged,'heavy',false).escape)
  assert.ok(!test(paid,'heavy',false).zero)

  // One free side. At c its base suffices. Above c the retained
  // winners, and in a different instance the pulse alone, matter.
  for (const i of outside) {
    const other=join(outside.filter(j=>j!==i).map(param))
    const block=(n,local=L,signal=wire)=>
      join([imax(R,other),local,signal,imax(num(n),param(i))])
    const boundary=block(c)
    test(boundary,'cheap',true)
    assert.ok([pulse,...high.rows].every(x=>x[i] || boundary(x)>c))
    const miss=test(block(c+1),'filter',false)
    assert.ok(miss.lower && miss.escape && !miss.upper)
    if (h===1) assert.equal(miss.used,A+3)
    const pulseOnly=block(c+1,L,num(0))
    test(pulseOnly,'filter',true)
    assert.ok(pulseOnly(pulse)<=c && high.rows.every(x=>pulseOnly(x)>c))
    const costly=block(H,join(M)), hidden=max(costly,imax(t,param(i)))
    assert.ok(costly(pulse)>c && small.every(x=>costly(x)===hidden(x)))
    test(costly,'filter',true)
    test(hidden,'top',false)
  }

  // Two free outside lines. The first costs too much, and the
  // second has only one winning row despite its inexpensive axis.
  if (k>1) {
    const i=param(h), j=param(d-1)
    const rest=join(O.slice(1,-1))
    const u=join([L,wire,imax(R,rest),imax(num(c+1),i),
      imax(imax(num(c+1),join(M)),j),imax(succ(succ(succ(j))),j)])
    const {signal}=high.blocks.at(-1)
    assert.deepEqual(high.rows.filter(x=>u(x)<=c),[signal])
    assert.ok(u(pulse)>c)
    test(u,'filter',true)
  }

  // Force exactly one successful third question. For h=k=1 use
  // the low batch. For h=1,k=2 pay too much on the first free
  // side and make the last side essential in the retained batch.
  if (h!==1 || k>2) return
  const j=d-1, y=param(j)
  const guard=k===1 ? gate(M,num(c+1))
    : join([L,wire,imax(num(c+1),param(h)),imax(gate(M,num(c+1)),y)])
  for (const e of [2,3]) {
    const u=max(guard,imax(max(shift(y,5-e),shift(t,e)),y))
    const batch=k===1 ? low : high
    const {side,signal}=batch.blocks.at(-1)
    assert.deepEqual(batch.rows.filter(x=>u(x)<=batch.n),[e===2 ? signal : side])
    const r=test(u,k===1 ? 'heavy' : 'filter',true)
    assert.equal(r.used,A+3)
    assert.equal(m.decide(u,e===2 ? 1 : 3).answer,false)
    ++stats.wrongOffsets
  }
}

let seed=0x3b10c45
function random(n) {
  seed=(Math.imul(seed,1664525)+1013904223)>>>0
  return Math.floor(seed*n/2**32)
}
function generate(U,depth) {
  if (!depth || !random(4)) return random(4) ? param(random(U)) : num(random(1000))
  const left=generate(U,depth-1)
  const op=random(5)
  if (!op) return succ(left)
  return (op<3 ? max : imax)(left,generate(U,depth-1))
}
function trees(U,size) {
  const terms=[[],[num(0),...range(U).map(param)]]
  for (let n=2;n<=size;n++) {
    const row=terms[n-1].map(succ)
    for (let j=1;j<n-1;j++) for (const l of terms[j])
      for (const r of terms[n-j-1]) row.push(max(l,r),imax(l,r))
    terms.push(row)
  }
  return terms.flat()
}
for (let U=3;U<=7;U++) for (let h=1;h<U-1;h++) {
  const m=split(h,U-1-h)
  ++stats.splits
  controls(m)
  boundControls(m)
  if (U<=4) for (const u of trees(U,10-U)) verify(m,u,'syntax')
  const {d,c,outside,markers}=m
  const t=param(d), M=markers.map(param)
  for (let q=0;q<160;q++) {
    const u=generate(U,6)
    verify(m,u,'random')
    verify(m,imax(u,param(random(d))),'random')
    // Bias toward branch changes by wiring a random set of lines
    // and placing the marker price close to the lower cut.
    const price=gate(M,num(c-2+random(4)))
    const wires=outside.filter(()=>random(2)).map(i=>imax(t,param(i)))
    if (random(2)) wires.push(gate(M,t))
    const floors=outside.map(i=>imax(num(random(2*c+1)),param(i)))
    verify(m,join([join(range(d).map(param)),price,...wires,...floors]),'random')
  }
}
console.log(stats)
console.log({known})

// Check just the integer identities and budgets at larger widths.
// No large batches or truth tables are constructed here.
let counts=0, prior, best
for (let U=3n;U<=513n;U++) for (let h=1n;h<U-1n;h++) {
  const k=U-h-1n, a=2n**h-1n, z=2n**k-1n
  const A=a*z+h*(a-1n)*z+k*(z+1n)*a+h*(2n**(h-1n)-1n)
  const P=U*2n**(U-1n)-(h+2n)*2n**(h-1n)
  const R=P+1n-(U+1n)*2n**(U-2n)
  assert.equal(A,P-(U+h)*2n**k+h+1n)
  assert.ok(3n*k<=A && h+2n*k<=A)
  assert.ok(1n+3n*(k-1n)<=R && R+4n<=A+3n)
  assert.equal(R+4n===A+3n,h===1n)
  assert.equal(h+2n*k===A,h===1n && k===1n)
  const N=P+2n, T=A+3n
  assert.ok(T<N && 82n*N<=191n*T)
  assert.equal(82n*N===191n*T,h===1n && k===4n)
  assert.equal(2n*T<N,h===1n && k>=2n)
  if (h>1n) assert.equal(prior-(N-T),(2n*h+k-1n)*2n**k+1n)
  prior=N-T
  if (h===1n || T>best.T) best={h,T}
  else assert.ok(T<best.T)
  if (k===1n) {
    const right=U%2n===0n ? U>=18n : U>=5n
    assert.equal(best.h,U/2n+BigInt(right))
  }
  if (h===9n && k===7n) console.log({h,k,A,P,R,N,T})
  ++counts
}
console.log({counts})
if (process.argv.includes('--check')) {
  assert.equal(counts,130816)
  assert.deepEqual(stats,{
    splits:15,grid:37695,syntax:36200,random:7200,controls:339,
    total:22403,escapeOnly:19487,numericOnly:1046,
    heavy:3628,signal:25525,top:1685,cheap:12211,filter:690,filteredYes:655,
    heavyFull:3628,topFull:1135,filterFull:242,wrongOffsets:4
  })
}

if (process.argv.includes('--check')) {
  assert.deepEqual(known,{
    cases:43739,zeroDepth:13964,shallow:37455,boundary:15,
    axes:16668,origin:10907,direct:13567,
    low:1907,filter:690,lowFull:1907,filterFull:242,underTop:15,underSide:15
  })
}
