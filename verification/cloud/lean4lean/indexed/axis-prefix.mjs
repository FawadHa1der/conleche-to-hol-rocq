// Independent finite experiments. Saturate two grammars on a common
// box, then compare the unrestricted grammar to the imax-free one.
import assert from 'node:assert/strict'

function box(u, h) {
  if (!u) return [[]]
  return box(u - 1, h).flatMap(xs =>
    Array.from({length: h + 1}, (_, i) => [i, ...xs]))
}

function saturate(xs, u, d, guarded) {
  const columns = new Map()
  const add = a => columns.set(a.join(), a)
  add(xs.map(() => 0))
  for (let i = 0; i < u; i++) add(xs.map(p => p[i]))
  for (let k = 0; k <= d; k++) {
    if (k) for (const a of [...columns.values()]) add(a.map(x => x + 1))
    let old = 0
    while (old < columns.size) {
      const levels = [...columns.values()]
      for (const [i, a] of levels.entries()) for (const [j, b] of levels.entries()) {
        if (i < old && j < old) continue
        const m = a.map((x, p) => Math.max(x, b[p]))
        add(m)
        if (guarded) add(m.map((x, p) => b[p] ? x : 0))
      }
      old = levels.length
    }
  }
  return columns
}

function search(u, d) {
  const xs = box(u, 2 * d + 2)
  const at = p => p.reduceRight((n, x) => (2 * d + 3) * n + x, 0)
  const axes = Array.from({length: u}, (_, i) => i)
  const p = (i, h) => at(axes.map(j => i === j ? h : 0))
  const H = d + 2
  const hi = axes.map(i => p(i, H)), lo = axes.map(i => p(i, 1))
  const simple = saturate(xs, u, d, false)
  const all = saturate(xs, u, d, true)
  let pairs = 0, onlyFirst = 0, onlySecond = 0
  const sigs = new Map()
  for (const [key, v] of all) {
    const offset = hi.map(q => Math.min(v[0], v[q] - H))
    const fit = b => v[at(offset.map(t => t < 0 ? b + 1 : b - t))] <= b
    const a = fit(v[0]), b = fit(v[0] + 1)
    if (!a && b) onlyFirst++
    if (a && !b) onlySecond++
    assert.equal(a && b, simple.has(key))
    if (!(a && b)) continue
    for (const [q, z] of xs.entries()) {
      const y = Math.max(v[0], ...offset.map((t, i) => t < 0 ? 0 : z[i] + t))
      assert.equal(y, v[q])
    }
    for (const w of all.values()) {
      pairs++
      let cuts = 0, gap = false, tail = d + 2, exit = false
      for (let q = 0; q < xs.length; q++) {
        if (w[q] + d < v[q]) gap = true
        for (let t = w[q]; t < v[q] && t <= d; t++) cuts |= 1 << t
      }
      for (const i of axes) {
        const q = hi[i]
        if (v[q] >= H && w[q] < v[q]) tail = Math.min(tail, w[lo[i]])
        if (v[q] >= H && w[q] < H) exit = true
      }
      assert.equal(gap, exit)
      for (let t = 0; t <= d; t++) {
        assert.equal(Boolean(cuts & (1 << t)), t >= tail || (w[0] <= t && t < v[0]))
      }
      const sig = {start:w[0], end:v[0], cuts, gap, tail, exit}
      sigs.set(JSON.stringify(sig), sig)
    }
  }
  for (const x of sigs.values()) for (const y of sigs.values()) {
    const block = [x, y]
    let frontier = 0
    for (let n = 0; n < 2; n++) {
      const next = block.find(r => r.start <= frontier && frontier < r.end)
      if (!next) break
      frontier = next.end
    }
    const run = block.some(r => r.tail <= frontier)
    const cuts = x.cuts | y.cuts
    for (let k = 0; k <= d + 1; k++) {
      const mask = (1 << k) - 1
      assert.equal((cuts & mask) === mask, k <= frontier || run)
    }
    const numerical = cuts === (1 << (d + 1)) - 1
    assert.equal(numerical && (x.gap || y.gap), run && (x.exit || y.exit))
  }
  return [u, d, all.size, simple.size, onlyFirst, onlySecond, pairs, sigs.size ** 2]
}

const results = [[1,2],[2,0],[2,1],[2,2],[3,0]].map(([u,d]) => search(u,d))
// A clean guarded row crosses every positive cut off-axis while all
// its axis witnesses are confined to cut zero.
function hidden(x, y) {
  return Math.max(1, y ? Math.max(x + 1, y) : 0)
}
for (const b of [1, 2, 3, 10, 1009]) {
  assert.equal(hidden(b, 1), b + 1)
  assert.ok(hidden(b, 0) <= b && hidden(0, b) <= b)
}

if (process.argv.includes('--check')) {
  // U, d, unrestricted / simple columns, first / second test alone
  // fails, ordered rows tested, two-row signature pairs
  assert.deepEqual(results, [
    [1,2,14,9,1,4,126,784],
    [2,0,6,4,0,2,24,4],
    [2,1,52,13,0,28,676,100],
    [2,2,373,29,8,199,10817,784],
    [3,0,35,8,0,27,280,4]
  ])
  const sum = i => results.reduce((s, row) => s + row[i], 0)
  console.log(`Recognized ${sum(3)} of ${sum(2)} columns. Checked ${sum(6)} rows and ${sum(7)} ordered signature pairs.`)
} else console.table(results)
