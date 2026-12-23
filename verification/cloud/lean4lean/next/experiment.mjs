// Independent finite checks of the graph operations. All sets in this
// file are bit masks. No prover output is read. Run with Node 24.
import assert from 'node:assert/strict'

const masks = [0, 1, 2, 3] // subsets of a two-element token space
const tokens = [0, 1]
const has = (s, x) => Boolean(s & (1 << x))
const subset = (x, y) => !(x & ~y)
const bits = x => tokens.filter(t => has(x, t))
const close = (type, le, X) => bits(type).reduce((Y, y) =>
  bits(X).some(x => le(x, y)) ? Y | (1 << y) : Y, 0)
const valid = (type, le, X) =>
  subset(X, type) && close(type, le, X) === X
const orders = [
  (s, t) => s === t, // discrete
  (s, t) => s <= t   // chain
]

// A directed supremum in this finite space belongs to the family.
// Enumerate the monotone maps on all raw inputs, including invalid ones.
const maps = Array.from({length: 256}, (_, i) =>
  masks.map(F => (i >> (2 * F)) & 3)).filter(f =>
  masks.every(X => masks.every(Y => !subset(X, Y) || subset(f[X], f[Y]))))
assert.equal(maps.length, 36)

const row = (graph, F) => (graph >> (2 * F)) & 3
const lookup = (graph, X) => masks.reduce((out, F) =>
  subset(F, X) ? out | row(graph, F) : out, 0)
const record = (C, b) => masks.reduce((graph, F) =>
  graph | (b[C(F)] << (2 * F)), 0)

const counts = {products: 0, functions: 0, graphs: 0, beta: 0, eta: 0}
for (const input of orders) for (const output of orders) {
  const C = F => close(3, input, F)
  const elements = masks.filter(X => valid(3, input, X))
  for (const B of maps) {
    // B[X] is the decoded token set D(B(X)), varying with X.
    const product = record(C, B)
    counts.products++
    const isElement = graph => subset(graph, product) &&
      masks.every(F => masks.every(G => !subset(F, C(G)) ||
        subset(close(row(product, G), output, row(graph, F)), row(graph, G))))

    const realized = new Set()
    for (const b of maps) {
      if (!elements.every(X => valid(B[X], output, b[X]))) continue
      const graph = record(C, b)
      counts.functions++
      assert.ok(isElement(graph))
      realized.add(graph)
      for (const X of elements) {
        assert.equal(lookup(graph, X), b[X])
        counts.beta++
      }
    }
    for (let graph = 0; graph < 256; graph++) {
      if (!isElement(graph)) continue
      counts.graphs++
      const observed = masks.map(X => lookup(graph, X))
      for (const X of elements) assert.ok(valid(B[X], output, observed[X]))
      assert.equal(record(C, observed), graph)
      assert.ok(realized.has(graph))
      counts.eta++
    }
  }
}

// Controls. With no upward closure, an observation at the empty
// input propagates to larger inputs on reconstruction and eta fails.
const incomplete = 1
const discrete = F => F
assert.equal(record(discrete, masks.map(X => lookup(incomplete, X))), 85)
// With an invalid argument, beta can fail even for the identity.
const chain = F => close(3, orders[1], F)
assert.equal(lookup(record(chain, masks), 1), 3)
assert.equal(valid(3, orders[1], 1), false)

// u = alpha+1 and v = max(u,2) look identical to the unmarked
// interpretation at cutoff four. A high primary and low secondary
// assignment reveal the discrepancy through a bare atom.
const u = a => a + 1
const v = a => Math.max(u(a), 2)
const unmarked = i => i <= 2 ? 'empty' : i === 3 ? 'atom' : i
for (let a = 0; a <= 64; a++) assert.equal(unmarked(u(a)), unmarked(v(a)))
const marker = (f, a, b, m) => f(a) >= 4 && f(b) === m
assert.equal(marker(u, 3, 0, 1), true)
assert.equal(marker(v, 3, 0, 1), false)
console.log('Finite graph checks only', counts)
console.log('Two failed naive laws and the hidden level difference reproduced')
