// Finite independent controls for EscapeExact. Variables are in
// valuation order: markers, outside coordinates, then signal t.
// No theorem data or checker calls. Every tested input vanishes at 0.
import assert from 'node:assert/strict'
const range=n=>Array.from({length:n},(_,i)=>i)
const imax=(a,b)=>b?Math.max(a,b):0
const max=xs=>Math.max(0,...xs)
const ref=xs=>imax(1+xs.reduce((r,x)=>Math.max(r,imax(r+1,x)),max(xs)),max(xs))
const price=(h,k)=>!h?k+1:h===1?(k?k+3:2):h+k+(k?3:2)
const stats={splits:0,levels:0,gaps:0,trials:0,locks:0,prices:0,prefixes:0,
  alternatives:0,same:0,spare:0,repeat:0,loudTwo:0,shared:0,overcount:0,boundedSavings:0,capFailures:0,markerOverlap:0}

function board(h,k) {
  const d=h+k,n=d+1,c=n+2
  const marker=range(h), ordinary=range(d), routes=range(k+1)
  const axis=i=>range(n).map(j=>Number(i===j))
  const line=(i,t)=>range(n).map(j=>j===d?t:Number(i===k?j<h:j===h+i))
  // Independent oracle: enumerate the ENTIRE ternary grid and compare
  // the nested imax output with the input plus the output depth.
  // The tall value exceeds all generated prices and term heights.
  // Report positive witnesses and sampled negatives only.
  const grid=range(3**n).map(q=>{
    const xs=range(n).map(i=>[0,1,32768][Math.floor(q/3**i)%3])
    const m=xs.slice(0,h), outside=max(xs.slice(h,d))
    const v=Math.max(n+1,imax(ref(xs),outside),m.reduce(imax,c),
      m.reduce(imax,xs[d]),ref(m))
    return [xs,v]
  })
  function oracle(f) {
    assert.equal(f(axis(-1)),0)
    let yes=false
    for (const [xs,v] of grid) if (f(xs)+c<v) yes=true
    return yes
  }

  // Compare a two-read test per line against the smaller adaptive
  // tree. The latter shares a bound across lines. Omit dummy queries.
  function separate(ask) {
    const axes=ordinary.map(i=>ask(axis(i)))
    const payments=routes.map(j=>{
      const m=j<k?axes[h+j]:ask(line(k,0))
      return ask(line(j,m+1))<=m
    })
    return axes.includes(0)||payments.includes(true)
  }
  function solve(ask) {
    const scan=is=>is.map(i=>ask(axis(i))).includes(0)
    if (!h) return scan(range(n))
    if (!k) {
      const m=ask(line(k,0)), hit=ask(line(k,m+1))<=m
      return (h===1?m===0:scan(marker))||hit
    }
    if (ask(axis(d))) return scan(ordinary)
    const bound=ask(range(n).fill(1))
    const free=routes.map(i=>ask(line(i,bound+1))<=bound)
    return (h>1&&scan(marker))||free.includes(true)
  }
  // A model with a known finite price cap appears cheaper. Reuse
  // that cap in place of the adaptive all-ones reading.
  function bounded(ask) {
    if (!h) return solve(ask)
    const scan=is=>is.map(i=>ask(axis(i))).includes(0)
    if (k && ask(axis(d))) return scan(ordinary)
    const free=routes.map(i=>ask(line(i,256))<=255)
    return ((!k||h>1)&&scan(marker))||free.includes(true)
  }
  function record(f,machine) {
    const path=[]
    const result=machine(xs=>{
      const y=f(xs)
      path.push({xs,y})
      return y
    })
    return {result,path}
  }
  let worst=0
  function check(f) {
    const gap=oracle(f)
    const {result,path}=record(f,solve)
    assert.equal(result,gap)
    assert.equal(separate(f),gap)
    assert.ok(f(range(n).fill(1))<=255)
    const cheaper=record(f,bounded)
    assert.equal(cheaper.result,gap)
    assert.ok(cheaper.path.length<=price(h,k)-Number(h>0&&d>1))
    worst=Math.max(worst,path.length)
    assert.ok(path.length<=price(h,k))
    ++stats.levels
    if (gap) ++stats.gaps
    return gap
  }
  // Ordered syntax trees over zero, variables, successor, max and
  // imax. Exhaust through five nodes on the smaller boards.
  const atoms=[()=>0,...range(n).map(i=>xs=>xs[i])]
  const terms=[[],atoms]
  for (let size=2;size<=(n<=4?5:3);size++) {
    const here=terms[size-1].map(a=>xs=>1+a(xs))
    for (let i=1;i<size-1;i++) for (const a of terms[i]) for (const b of terms[size-1-i])
      here.push(xs=>Math.max(a(xs),b(xs)),xs=>imax(a(xs),b(xs)))
    terms.push(here)
  }
  for (const f of terms.flat()) if (!f(axis(-1))) check(f)
  if (h) check(xs=>max(xs.slice(0,d)))
  assert.equal(worst,price(h,k))
  ++stats.splits
  if (!h) return

  // EscapePrice: charge marker i while it is active, plus one price
  // gated on all markers. Quiet charges t only on a live line.
  const full=xs=>marker.every(i=>xs[i]>0)
  const live=(xs,j)=>j===k?full(xs):xs[h+j]>0
  const fire=(xs,j)=>j===h?full(xs):xs[j]>0
  const keys=range(h+1)
  const single=(xs,i,length)=>xs[i]>0&&xs.slice(0,length).every((x,j)=>j===i||!x)
  const m=h>1?h:0
  const toll=(p,xs)=>Math.max(max(xs.slice(0,d)),...marker.map(i=>imax(p[i],xs[i])),
    xs.slice(0,h).reduce(imax,p[h]))
  function worlds(p) {
    const quiet=(xs,skip=-1)=>Math.max(toll(p,xs),
      ...routes.filter(j=>j!==skip).map(j=>j===k?
        xs.slice(0,h).reduce(imax,xs[d]):imax(xs[d],xs[h+j])))
    const loud=xs=>Math.max(toll(p,xs),xs[d])
    const mute=(f,i,l)=>xs=>imax(f(xs),max(xs.slice(0,l).filter((_,j)=>i!==j)))
    const exceptional=xs=>Math.max(toll(p,xs),
      imax(xs[d],max(xs.slice(0,d).filter((_,i)=>i!==h))))
    return {quiet,loud,quietEdits:[...range(m).map(i=>mute(quiet,i,d)),
      ...routes.map(j=>xs=>quiet(xs,j))],
      loudEdits:[...ordinary.map(i=>mute(loud,i,n)),...(k?[exceptional]:[])]}
  }
  function quietTags(p,xs) {
    const tags=range(m).filter(i=>single(xs,i,d)), lines=routes.filter(j=>live(xs,j))
    if (xs[d]>toll(p,xs)) {
      if (lines.length===1) tags.push(m+lines[0])
    } else if (full(xs)) tags.push(m+k+1)
    return tags
  }
  function loudTags(xs) {
    const tags=ordinary.filter(i=>single(xs,i,n))
    if (k&&xs[d]&&ordinary.every(i=>i===h||!xs[i])) tags.push(d)
    return tags
  }
  function cover(path,count,tags) {
    const seen=new Set()
    for (const {xs} of path) {
      const hits=tags(xs)
      assert.ok(hits.length<=1)
      for (const i of hits) seen.add(i)
    }
    assert.equal(seen.size,count)
  }

  // Probe schedules exercise both ways a shared quiet/loud prefix
  // can become costly. Each prelude is followed by a correct solver.
  function machine(mode) {
    return ask=>{
      if (mode===0) return separate(ask)
      if (mode>=2) {
        let t=mode*17
        for (let j=0;j<mode-2;j++) {
          const xs=range(n).map(i=>i===d?t:((i*7+mode+j+t)%5<2?1:0))
          if (mode<=3) { xs.fill(1); xs[d]=t }
          t=ask(xs)+j+1
        }
        const x=axis(0)
        x[d]=t
        const y=ask(x)
        ask([...x.slice(0,d),y+1])
      }
      return solve(ask)
    }
  }
  function lock(mode) {
    const ask=machine(mode)
    const p=keys.map(()=>0), fixed=new Set()
    const online=record(xs=>{
      for (const j of keys) if (!fixed.has(j)&&fire(xs,j)) {
        p[j]=xs[d]
        fixed.add(j)
        ++stats.prices
      }
      return worlds(p).quiet(xs)
    },ask)
    ++stats.locks
    const {quiet,loud,quietEdits,loudEdits}=worlds(p)
    const q=record(quiet,ask), l=record(loud,ask)
    assert.deepEqual(q,online) // replay against ONE globally fixed price vector
    assert.ok(!q.result&&!l.result)
    for (let i=1;i<=q.path.length;i++) {
      ++stats.prefixes
      const prefix=q.path.slice(0,i)
      for (const j of keys) {
        const first=prefix.find(r=>fire(r.xs,j))
        if (!first) continue
        assert.equal(first.xs[d],p[j])
        assert.ok(first.xs[d]<=toll(p,first.xs))
      }
    }
    const qt=xs=>quietTags(p,xs)
    cover(q.path,m+k+2,qt)
    cover(l.path,d+Number(k>0),loudTags)
    assert.equal(check(quiet),false)
    assert.equal(check(loud),false)
    for (const [trace,tags,edits] of [[q,qt,quietEdits],[l,loudTags,loudEdits]])
      for (const [i,g] of edits.entries()) {
        assert.ok(check(g))
        const changes=trace.path.filter(r=>g(r.xs)!==r.y)
        assert.ok(changes.length)
        for (const {xs} of changes) assert.deepEqual(tags(xs),[i])
        ++stats.alternatives
      }

    if (!k) return
    // A quiet transcript must charge m axes, k+1 high lines and an
    // earlier full-marker reading. Find the extra required query on
    // the quiet path, or two spare readings on the loud path.
    const i=q.path.findIndex((r,j)=>r.y!==l.path[j]?.y)
    if (i<0) {
      assert.deepEqual(q,l)
      assert.ok(q.path.some(r=>single(r.xs,h,n)&&!qt(r.xs).length))
      ++stats.same
    } else {
      const y=q.path[i].xs
      assert.deepEqual(q.path.slice(0,i),l.path.slice(0,i))
      assert.deepEqual(y,l.path[i].xs)
      assert.ok(xsInactive(y)&&y[d]>toll(p,y))
      const [j]=qt(y)
      if (j===undefined) ++stats.spare
      else {
        assert.ok(j<m)
        const x=q.path.find(r=>r.xs[j]).xs
        assert.ok(x[d]<=toll(p,x)&&x!==y)
        if (single(x,j,d)) {
          assert.deepEqual(qt(x),[j])
          ++stats.repeat
        } else {
          assert.deepEqual(loudTags(x),[])
          assert.deepEqual(loudTags(y),[])
          assert.ok(l.path.length>=d+3)
          ++stats.loudTwo
        }
      }
    }
    assert.ok(Math.max(q.path.length,l.path.length)>=price(h,k))
    ++stats.trials
  }
  const xsInactive=xs=>!routes.some(j=>live(xs,j))
  for (const mode of range(12)) lock(mode)

  // Independent counts can overcharge. One query may both probe
  // an ordinary axis (ignoring t) and distinguish an erased line.
  if (k) {
    const {quiet,quietEdits}=worlds(keys.map(()=>0))
    const row=line(0,2)
    assert.ok(single(row,h,d)&&quiet(row)!==quietEdits[m](row))
    ++stats.shared
  }
  if (h===1) {
    const {quiet,quietEdits}=worlds(keys.map(()=>0))
    const row=line(k,2)
    assert.ok(single(row,0,d)&&quiet(row)!==quietEdits[k](row))
    ++stats.markerOverlap
  }
  // E.g. h=1,k=2: 3 ordinary axes plus 3 lines would predict 6,
  // yet 5 readings suffice. The overlap above prevents this sum.
  if (d+k+1>price(h,k)) ++stats.overcount
  // Replaying the cheaper classifier outside its cap. These two
  // worlds first agree on the whole path. Raising t once more on
  // the full line exposes a difference and the escape.
  const {quiet,quietEdits}=worlds(keys.map(j=>j===h?256:0))
  const open=quietEdits[m+k]
  const a=record(quiet,bounded), b=record(open,bounded)
  assert.deepEqual(a,b)
  assert.equal(a.result,false)
  assert.equal(oracle(quiet),false)
  assert.equal(oracle(open),true)
  assert.equal(solve(quiet),false)
  assert.equal(solve(open),true)
  assert.notEqual(quiet(line(k,257)),open(line(k,257)))
  ++stats.capFailures
  if (a.path.length<price(h,k)) ++stats.boundedSavings
}
for (let n=1;n<=7;n++) for (let h=0;h<n;h++) board(h,n-h-1)
console.log(stats)

if (process.argv.includes('--check'))
  assert.deepEqual(stats,{splits:28,levels:11793,gaps:11079,trials:180,locks:252,
    prices:924,prefixes:3095,alternatives:2544,same:15,spare:82,repeat:32,loudTwo:51,
    shared:15,overcount:7,boundedSavings:20,capFailures:21,markerOverlap:6})
