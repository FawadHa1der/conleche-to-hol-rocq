// Independent finite experiment for MarkerWorld.out with arbitrary input.
// Coordinates are in valuation order (low bit first). No Rocq data or
// oracle. All claims about rays below are checked at sampled heights.
import assert from 'node:assert/strict'

const range=n => Array.from({length:n},(_,i) => i)
const imax=(a,b) => b ? Math.max(a,b) : 0
const bump=(xs,z) => xs.reduce((p,x) => Math.max(p,imax(p+1,x)),z)
const mask=xs => xs.reduce((w,x,i) => x ? w|(1<<i) : w,0)
const bits=(n,w) => range(n).filter(i => (w>>i)&1)
const max=xs => Math.max(0,...xs)
const ref=xs => imax(1+bump(xs,max(xs)),max(xs))
const below=(xs,ys) => xs.every((x,i) => x<=ys[i])
const raise=(xs,d) => xs.map(x => x ? x+d : 0)
const score=(h,k,n=h+k+1) => n*2**(n-1)-(h+1)*2**h+h*2**(h-1)
const stats={splits:0,rows:0,outer:0,inner:0,extra:0,above:0,ties:0,minima:0,
  repairs:0,raised:0,noEscape:0,escape:0,hidden:0,blindRows:0,zero:0,positive:0}

// Evaluate WinnerErase.edit directly. Compute the maximum over all
// marks except w by combining the prefix before w and suffix after it.
function prices(d,keep) {
  const supports=range(1<<d).map(w => bits(d,w))
  const edits=supports.flatMap((on,w) => keep(on) ? on.map(i => ({on,w,i})) : [])
  function read(xs) {
    const peak=max(xs), bare=bump(xs,peak)
    const marks=supports.map(on => on.reduce((a,i) => imax(a+1,xs[i]),peak+1))
    const omit=[]
    let left=bare, right=0
    for (const v of marks) { omit.push(left); left=Math.max(left,v) }
    for (let w=marks.length-1;w>=0;--w) {
      omit[w]=Math.max(omit[w],right)
      right=Math.max(right,marks[w])
    }
    const other=xs.map((_,i) => 1+bump(xs,max(xs.filter((_,j) => i!==j))))
    return (w,i) => imax(Math.max(omit[w],other[i]),peak)
  }
  return {edits,read}
}

function model(h,k) {
  const n=h+k+1, b=n+1, c=b+1
  const outer=prices(n,on => on.some(i => h<=i && i<n-1)), inner=prices(h,() => true)
  const labels=outer.edits.concat(inner.edits)
  assert.equal(labels.length,score(h,k))
  const point=range(n).map(i => Number(i<h))
  const ray=t => point.slice(0,-1).concat(t)
  const batch=labels.map(({w,on,i}) => {
    const xs=range(n).map(j => (w>>j)&1)
    xs[i]=c-on.length
    return xs
  })
  batch.push(ray(c+1))
  function evaluate(xs) {
    const m=xs.slice(0,h), o=max(xs.slice(h,-1)), t=xs[n-1]
    const R=ref(xs), L=ref(m), drop=Math.max(imax(R,o),L)
    const signal=m.reduce(imax,t), base=Math.max(drop,m.reduce(imax,c))
    const v=Math.max(b,base,signal), q=Math.max(drop,signal)
    return {m,o,t,R,L,drop,base,v,q,signal}
  }
  return {n,b,c,point,ray,batch,labels,outer,inner,evaluate}
}

function cube(n,alphabet,f) {
  for (let r=0;r<alphabet.length**n;r++) {
    let k=r
    const xs=[]
    for (let i=0;i<n;i++) {
      xs.push(alphabet[k%alphabet.length])
      k=Math.floor(k/alphabet.length)
    }
    f(xs)
  }
}

// Candidate adaptive escape test. For ordinary slots a live singleton
// suffices. The signal can affect the output with one outside slot, or
// when all markers are active. Probe each such minimal support above
// the input's observed price with t switched off.
function adaptive(h,k,f) {
  const n=h+k+1, c=n+2, point=range(n).map(i => Number(i<h))
  const unit=j => range(n).map(i => Number(i===j))
  const origin=f(unit(-1))
  for (let i=0;i<n-1;i++) {
    const xs=unit(i)
    xs[i]=origin+c+1
    if (f(xs)<xs[i]) return true
  }
  for (const xs of [point,...range(k).map(i => unit(h+i))]) {
    xs[n-1]=f(xs)+c+1
    if (f(xs)<xs[n-1]) return true
  }
  return false
}

// A failed high probe rules out its own low probe. The first high
// success leaves enough room for the remaining low probes and point.
// Save the full-marker winner at index zero until the last decision.
const paths={origin:0,paired:0,extra:0,last:0,fullBudget:0}
function optimized(h,{n,b,c,batch,labels,point}) {
  const paired=[], extra=[batch.at(-1)]
  let last
  for (const [j,{w,i}] of labels.entries()) {
    const high=batch[j], low=high.slice()
    --low[i]
    if (w===mask(point) && i===0) last={high,low}
    else if ((w & mask(point))===mask(point)) extra.push(high)
    else paired.push({high,low})
  }
  assert.ok(last && extra.length>=1)
  assert.equal(paired.length+extra.length+1,batch.length)
  return f=>{
    let used=0
    const ask=xs=>{ ++used; return f(xs) }
    function finish(path,answer) {
      ++paths[path]
      if (used===batch.length+1) ++paths.fullBudget
      assert.ok(used<=batch.length+1)
      return {path,used,answer}
    }
    if (ask(range(n).fill(0))!==0) return finish('origin',false)
    for (let i=0; i<paired.length; ++i) {
      if (ask(paired[i].high)<=c)
        return finish('paired',ask(point)<=b || paired.slice(i).some(({low})=>ask(low)<=b))
    }
    for (const high of extra)
      if (ask(high)<=c) return finish('extra',ask(point)<=b)
    return finish('last',ask(last.low)<=b)
  }
}

function corner(h,k) {
  const m=model(h,k), {b,c,n,inner,point,evaluate}=m
  const solve=optimized(h,m)
  const hit=xs=>{
    const {m:markers,o,R,signal}=evaluate(xs)
    return Math.max(imax(R,o),inner.read(markers)(mask(point),0),signal)
  }
  const blocked=xs=>Math.max(hit(xs),xs.slice(0,h).reduce(imax,c))
  const high=point.slice(), low=point.slice()
  high[0]=c-h
  low[0]=b-h
  assert.equal(hit(high),blocked(high))
  assert.equal(hit(low),b)
  assert.equal(blocked(low),c)
  // The higher observation alone cannot distinguish the two worlds.
  // The cheaper observation detects both the edit and the gated floor.
  for (const [f,answer] of [[hit,true],[blocked,false],[xs=>evaluate(xs).q,false]]) {
    assert.deepEqual(solve(f),{path:'last',used:score(h,k)+2,answer})
    assert.equal(f(low)<=b,f(point)<=b && f(high)<=c)
    assert.equal(f(range(n).fill(0)),0)
  }
}

function test(h,k) {
  if (h+k<=4) corner(h,k)
  ++stats.splits
  const {n,b,c,point,ray,batch,labels,outer,inner,evaluate}=model(h,k)
  const extra=labels.length, index=new Map(labels.map(({w,i},j) => [w*n+i,j]))
  assert.equal(index.size,extra)
  // Adversary for a test list with bounded signal heights. Make
  // dependence on t invisible behind the high all-marker guard.
  const H=4096
  function blind({m,o,t}) {
    const open=Math.max(max(m),imax(t,o),m.reduce(imax,H))
    return [open,Math.max(open,m.reduce(imax,t))]
  }
  function visit(xs,focus) {
    ++stats.rows
    const {m,o,t,R,L,drop,base,v,q,signal}=evaluate(xs)
    const a=outer.read(xs), z=inner.read(m)
    if (n>=3) {
      const [open,closed]=blind({m,o,t})
      assert.ok(t<=H && open===closed && v<=closed+c)
      ++stats.blindRows
    }
    // base misses b, q misses c. Above c, the output is at most
    // the input plus one for every single winner edit, ruling out
    // a depth-c gap on these rows even when all numerical tests pass.
    assert.ok(v<=b || base>b)
    assert.ok(v<=Math.max(c,q))
    // Gating t in q keeps the zero set of drop. Every max(1,y)
    // agrees with y at positive q, for both edits and deletion.
    assert.equal(Math.max(1,drop)!==drop,q===0)
    ++stats[q===0 ? 'zero' : 'positive']
    let hit=-1, answer
    for (let j=0;j<labels.length;j++) {
      const {w,i}=labels[j]
      const y=j<outer.edits.length ? Math.max(signal,imax(a(w,i),o),L)
                                  : Math.max(signal,imax(R,o),z(w,i))
      assert.ok(y<=q && v<=y+c)
      assert.equal(Math.max(1,y)!==y,q===0)
      if (y===q) continue
      assert.equal(y,q-1)
      assert.equal(hit,-1)
      hit=j
      answer=y
      ++stats[j<outer.edits.length ? 'outer' : 'inner']
    }
    if (drop!==q) {
      assert.equal(hit,-1)
      hit=extra
      answer=drop
      ++stats.extra
    }
    if (focus!==undefined) {
      assert.equal(hit,focus)
      assert.equal(q,v)
      assert.ok(answer<=v-1)
      return answer
    }
    if (v<=c) return
    ++stats.above
    // Project onto the high-cut batch, including tied maxima and
    // marker-only witnesses at t=0. The extra ray is needed only
    // when t alone puts the output above the cut.
    let j=extra
    if (drop>c) {
      const active=o ? xs : m, top=max(active), i=active.indexOf(top)
      if (i!==active.lastIndexOf(top)) ++stats.ties
      j=index.get(mask(active)*n+i)
    }
    assert.ok(batch[j] && below(batch[j],xs))
  }
  cube(n,n<=5 ? range(c+2) : [0,1,c+1],xs => visit(xs))
  const zero=range(n).fill(0)
  assert.equal(evaluate(zero).q,0)
  assert.equal(evaluate(zero).v,b)
  assert.equal(evaluate(point).v,c)
  assert.ok(evaluate(point).q<=b)
  // The origin, full-marker point and a high witness give the
  // three tests at 0,b,c. Every edit is bounded by q at 0 and b.
  for (const [j,xs] of batch.entries()) {
    assert.equal(evaluate(xs).v,c+1)
    for (const i of bits(n,mask(xs))) {
      const ys=xs.slice()
      --ys[i]
      assert.ok(evaluate(ys).v<=c)
    }
    ++stats.minima
    assert.ok(visit(xs,j)<=c)
    ++stats.repairs
    for (const d of [1,2,c+1,1000]) {
      const ys=raise(xs,d)
      assert.equal(evaluate(ys).v,c+1+d)
      assert.ok(visit(ys,j)<=c+d)
      ++stats.raised
    }
    if (j!==extra) ++stats.noEscape
  }
  // Raise only t, keeping marker cost bounded. Dropping the gated t
  // escapes. Keeping the floor (base) still escapes but misses b.
  const far=evaluate(ray(2*c+1))
  assert.ok(far.v>far.drop+c && far.v>far.base+c)
  assert.ok(far.v>Math.max(1,far.drop)+c) // shifting by 1 loses cut zero
  // Charging t unconditionally would break agreement for the
  // removal at positive q on the signal-only row.
  const only=evaluate(range(n).map(i => Number(i===n-1)))
  assert.equal(only.q,0)
  assert.ok(Math.max(only.drop,only.t)>0 && only.drop===0)
  ++stats.escape
  if (n>=3) {
    // A singleton missing a marker supplies all numerical cuts in
    // both cases. The two inputs separate only above H.
    for (const j of [...range(c+2),H,H+c+1]) {
      const xs=range(n).map(i => i===(h===1 ? h : 0) ? j : 0)
      const row=evaluate(xs)
      assert.deepEqual(blind(row),[j,j])
      assert.ok(row.v>j)
    }
    const far=evaluate(ray(H+c+1))
    const [open,closed]=blind(far)
    assert.ok(open+c<far.v && closed===far.v)
    for (const i of [0,1]) assert.equal(adaptive(h,k,xs => blind(evaluate(xs))[i]),i===0)
    ++stats.hidden
  }
}

for (let n=2;n<=8;n++) for (let h=1;h<n;h++) test(h,n-h-1)
console.log(stats)

// Independently enumerate syntax trees in three variables with zero,
// successor, max, imax (at most seven nodes). Compare direct crossings
// in a full box with the two batches and a branch on the unit point.
function syntax() {
  const terms=[[],[() => 0, xs => xs[0], xs => xs[1], xs => xs[2]]]
  for (let size=2;size<=7;size++) {
    const row=terms[size-1].map(f => xs => f(xs)+1)
    for (let left=1;left<size-1;left++) {
      for (const f of terms[left]) for (const g of terms[size-1-left])
        row.push(xs => Math.max(f(xs),g(xs)),xs => imax(f(xs),g(xs)))
    }
    terms.push(row)
  }
  const levels=terms.flat()
  const counts={terms:levels.length,tests:0,rank0:0,rankB:0,rankC:0,top:0,
    topGap:0,gapNoTop:0,heavyWin:0}
  for (const h of [1,2]) {
    const game=model(h,2-h), solve=optimized(h,game)
    const {n,b,c,batch,labels,point,evaluate}=game
    const rows=[]
    cube(n,range(c+2),xs => rows.push([xs,evaluate(xs).v]))
    const rays=[]
    cube(n,[0,1,2*c+1],xs => rays.push([xs,evaluate(xs).v]))
    const low=[point]
    for (const {w,on,i} of labels) {
      if (on.filter(j => j<h).length===h) continue
      const xs=range(n).map(j => (w>>j)&1)
      xs[i]=b-on.length
      low.push(xs)
    }
    assert.ok(low.length<=batch.length)
    function check(f) {
      const cuts=range(c+1).fill(false)
      for (const [xs,v] of rows) {
        const u=f(xs)
        for (let j=u;j<=c && j<v;j++) cuts[j]=true
      }
      const zero=f(rows[0][0])===0
      const light=f(point)<=b
      const atB=low.some(xs => f(xs)<=b)
      const witness=batch.find(xs => f(xs)<=c)
      const atC=witness!==undefined
      const top=zero && atB && atC
      assert.equal(solve(f).answer,top)
      assert.equal(cuts[b],atB)
      assert.equal(cuts[c],atC)
      assert.equal(cuts.every(Boolean),top)
      // Light inputs only need c. With a heavy unit point, a b hit
      // must miss a marker and the same support can grow to c.
      assert.equal(top,zero && (light ? atC : atB))
      if (atC) {
        for (const d of [1,2,c+1,1000]) {
          const ys=raise(witness,d)
          assert.ok(f(ys)<=c+d && evaluate(ys).v>c+d)
        }
      }
      const gap=rays.some(([xs,v]) => f(xs)+c<v)
      assert.equal(adaptive(h,2-h,f),gap)
      return {zero,atB,atC,light,top,gap}
    }
    // Four possible initial segments. Escape alone is insufficient,
    // as are the numerical tests alone. Gaps use output depth c.
    const controls=[
      [xs => Math.max(1,evaluate(xs).drop),false,true,true,true],
      [xs => evaluate(xs).base,true,false,true,true],
      [xs => evaluate(xs).q,true,true,false,false],
      [xs => Math.max(evaluate(xs).drop,xs[n-1]),true,true,false,false],
      [xs => max(xs),true,true,true,false],
      [xs => evaluate(xs).drop,true,true,true,true]
    ]
    for (const [f,...expected] of controls) {
      const {zero,atB,atC,gap}=check(f)
      assert.deepEqual([zero,atB,atC,gap],expected)
    }
    for (const f of levels) {
      ++counts.tests
      const {zero,atB,light,top,gap}=check(f)
      ++counts[!zero ? 'rank0' : !atB ? 'rankB' : !top ? 'rankC' : 'top']
      if (top && !light) ++counts.heavyWin
      if (gap) ++counts[top ? 'topGap' : 'gapNoTop']
    }
  }
  return counts
}
const counts=syntax()
console.log(counts,paths)

if (process.argv.includes('--check')) {
  assert.deepEqual(paths,{origin:18866,paired:25418,extra:4,last:34,fullBudget:34})
  assert.deepEqual(stats,{splits:28,rows:359415,outer:180641,inner:67177,extra:303,
    above:303308,ties:106277,minima:9503,repairs:9503,raised:38012,noEscape:9475,
    escape:28,hidden:27,blindRows:359369,zero:134,positive:359281})
  assert.deepEqual(counts,{terms:22140,tests:44280,rank0:18864,rankB:0,rankC:0,
    top:25416,topGap:23928,gapNoTop:17824,heavyWin:5})
}
