// Exhaust all topologically ordered mixed tables of at most four
// rows with body length at most two, and input words through length
// three. Direct substitution is an independent finite oracle for
// cached prefix costs and exact untouched residual words.
import assert from 'node:assert/strict'

function* words(n, depth) {
  yield []
  if (!depth) return
  for (const xs of words(n,depth-1))
    for (let i=0;i<n;i++) yield [i,...xs]
}
function* tables(n) {
  if (!n) { yield []; return }
  for (const xs of tables(n-1)) {
    yield [...xs,null]
    for (const body of words(n-1,2)) yield [...xs,body]
  }
}
function plan(ds,w) {
  let d=0
  for (let i=0;i<w.length;i++) {
    const [step,r]=ds[w[i]]
    d+=step
    if (r.length) return [d,[...r,...w.slice(i+1)]]
  }
  return [d,[]]
}
function oracle(rows,w) {
  const pending=w.slice()
  let steps=0
  while (pending.length && rows[pending[0]]!==null) {
    const i=pending.shift()
    pending.unshift(...rows[i])
    steps++
  }
  return [steps,pending]
}

const stats={tables:0,cases:0,neutrals:0,hiddenDefinitions:0,maxSteps:0,maxResidual:0}
for (let n=0;n<=4;n++) for (const rows of tables(n)) {
  stats.tables++
  const ds=[]
  for (const row of rows) {
    if (row===null) ds.push([0,[ds.length]])
    else {
      const [d,r]=plan(ds,row)
      ds.push([d+1,r])
    }
  }
  for (const w of words(n,3)) {
    const [d,r]=plan(ds,w)
    assert.deepEqual([d,r],oracle(rows,w))
    stats.cases++
    if (r.length) stats.neutrals++
    if (r.some(i=>rows[i]!==null)) stats.hiddenDefinitions++
    stats.maxSteps=Math.max(stats.maxSteps,d)
    stats.maxResidual=Math.max(stats.maxResidual,r.length)
  }
}
console.log(stats)
