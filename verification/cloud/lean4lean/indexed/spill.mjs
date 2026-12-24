// Executable model of opaque admissions with a true header bit.
// Only the oracle sees the secret. Evaluate the tree comparison recursively.
import assert from 'node:assert/strict'

const words = k => k ? words(k-1).flatMap(z => [z+'0',z+'1']) : ['']
const leaf = null
const fork = (left, right) => ({left, right})
function code(word, pad) {
  let t = fork(leaf, leaf)
  for (let j=0; j<pad; ++j) t = fork(t, leaf)
  for (let i=word.length-1; i>=0; --i)
    t = word[i]==='1' ? fork(leaf,t) : fork(t,leaf)
  return fork(leaf,fork(t,leaf))
}

const decline = -1, reject = 0, accept = 1
function compare(a,b,f) {
  if (!a && !b) return f<8 ? decline : accept
  if (!a || !b) {
    if (a) while ((a=a.right)) --f
    return f<3 ? decline : reject
  }
  if (f<=0) return decline
  const l = compare(a.left,b.left,f-1)
  return l===accept ? compare(a.right,b.right,f-1) : l
}

function solve(ask, prefixes, k, p, s) {
  const n=k+6+s
  const exact = v => ask(v,12+n+p)===accept
  const timed = (v,f) => ask(v.padEnd(n,'1'),f)===decline
  function read(out) {
    while (out.length<n) out += timed(out,out.length+11) ? '1' : '0'
    return out
  }
  // Optional s-bit extension. An earlier mismatching prefix must already
  // have hit in ascending order. Cover the two remaining cases down to
  // the last five bits, then use ordinary prefix probes.
  function finish(a,i) {
    if (i>s) return read(a)
    let ps=words(s-i).map(t => a+'1'+t).concat(a+'0'+'1'.repeat(s-i))
    while (ps[0].length<n) {
      for (const v of ps) if (timed(v,v.length+11)) return read(v+'1')
      ps=ps.map(v => v+'0')
    }
    return ps.slice(1).find(exact) ?? ps[0]
  }
  for (let i=0; i<=4; ++i) {
    for (const z of prefixes) {
      const a = z+'0'.repeat(i)
      if (!timed(a,k+11)) continue
      if (s) return finish(a,i)
      if (!i) {
        // A mismatch anywhere in the prefix can produce a timeout.
        for (const y of prefixes) for (const b of ['0','1']) {
          const v=y+b+'11111'
          if (exact(v)) return v
        }
      } else {
        const v=(a+'0').padEnd(n,'1')
        if (exact(v)) return v
        // The preceding round already excluded the all-ones suffix.
        if (i===4) return a+'10'
      }
      return read(a+'1')
    }
  }
  const [first,...rest] = prefixes.map(z => z+'000000')
  if (!s) return rest.find(exact) ?? first
  const z=rest.find(v => timed(v,k+11)) ?? first
  return read(z)
}

function experiment(games) {
  const stats={games:0, secrets:0, calls:0, cross:0, local:0, misses:0}
  for (const [k,p,s] of games) {
    const ws=words(k+6+s)
    const ts=new Map(ws.map(w => [w,code(w,p)]))
    const prefixes=words(k)
    // Try later prefixes first to exercise false timeouts across prefixes.
    if (!s && p%2) prefixes.reverse()
    ++stats.games
    let worst=0
    for (const w of ws) {
      let calls=0, hit=false
      const ask=(v,f) => {
        ++calls
        const reply=f<Math.max(9,w.length+p-18) ? decline : compare(ts.get(w),ts.get(v),f-1)
        if (!hit && calls<=5*prefixes.length && f===k+11 && reply===decline) {
          hit=true
          const i=v.indexOf('1',k)-k
          const a=v.slice(0,k+i), core=w.slice(0,k+6)
          if (core.startsWith(a+'1')) {
            if (i) assert.notEqual(core,v.slice(0,k+6))
          } else if (core.startsWith(a)) {
            assert.equal(core,(a+'0').padEnd(k+6,'1'))
            ++stats.local
          } else {
            assert.equal(i+s,0)
            assert.ok(core.endsWith('11111'))
            ++stats.cross
          }
        }
        return reply
      }
      assert.equal(solve(ask,prefixes,k,p,s),w)
      if (!hit) {
        assert.equal(w.slice(k,k+6),'000000')
        ++stats.misses
      }
      ++stats.secrets
      stats.calls+=calls
      worst=Math.max(worst,calls)
    }
    assert.equal(worst,6*2**k-1+s)
  }
  console.log(stats)
  return stats
}

const games=[]
for (let k=1; k<=6; ++k)
  for (let p=0; p<=23; ++p) games.push([k,p,0])
const stats=experiment(games)
if (process.argv.includes('--check')) assert.deepEqual(stats,{
  games:144, secrets:193536, calls:20967444, cross:1440, local:15120, misses:3024
})
if (process.argv.includes('--tail')) {
  const tail=experiment([1,2,3,4,5].map(s => [s+1,23-s,s]))
  if (process.argv.includes('--check')) assert.deepEqual(tail,{
    games:5, secrets:174592, calls:19049250, cross:0, local:13640, misses:2728
  })
}
