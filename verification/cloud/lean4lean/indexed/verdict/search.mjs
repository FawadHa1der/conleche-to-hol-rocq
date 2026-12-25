// Independent syntax experiment over common-bottom de Bruijn terms.
// The checker calculates the first informative infer response. Every
// observed failure in this closed sample is an argument type mismatch.
// No proof source, .vo, checker implementation or evidence archive is read.
import assert from 'node:assert/strict';

const B = 'B';
const arrow = (l, r) => [l, r];
const right = n => n ? arrow(B, right(n - 1)) : B;
const spine = a => a === B ? 0 : 1 + spine(a[1]);
const nodes = a => a === B ? 3 : 1 + nodes(a[0]) + nodes(a[1]);
const same = (a, b) => a === b || (a !== B && b !== B &&
  same(a[0], b[0]) && same(a[1], b[1]));
function compare(a, b) {
  if (a === B) return b === B ? 1 : 5;
  if (b === B) return 4 + spine(a[0]);
  if (same(a, b) && nodes(a) <= 256) return 1;
  const left = compare(a[0], b[0]);
  return 1 + (same(a[0], b[0]) ? Math.max(left, compare(a[1], b[1])) : left);
}

// Variables are natural numbers. A lambda stores its argument type.
// Applications store both subterms, without an explicit type.
const lam = (type, body) => ({type, body});
const app = (fn, arg) => ({fn, arg});
const size = t => Number.isInteger(t) ? 1 :
  'type' in t ? 1 + size(t.body) : 1 + size(t.fn) + size(t.arg);
const I = lam(B, 0);
const dup = lam(B, app(0, 0));
const omega = app(dup, dup);
function infer(t, ctx = []) {
  if (Number.isInteger(t)) {
    assert(t < ctx.length);
    return [1, ctx[t]];
  }
  if ('type' in t) {
    const [k, out] = infer(t.body, [t.type, ...ctx]);
    return [Math.max(2, k), out && arrow(t.type, out)];
  }
  const [k, op] = infer(t.fn, ctx);
  if (!op) return [k, null];
  const [j, arg] = infer(t.arg, ctx);
  if (!arg) return [Math.max(k, j, 2), null];
  if (op === B) return [Math.max(k, j, 5), null];
  return [Math.max(k, j, 2, 1 + compare(op[0], arg)),
          same(op[0], arg) ? op[1] : null];
}

// The spine is closed, so its arguments can be substituted simultaneously
// under binders without shifting free variables in the replacements.
function batch(t) {
  const args = [];
  while ('fn' in t) { args.push(t.arg); t = t.fn; }
  if (!args.length) return null;
  const bindings = [];
  while (args.length && !Number.isInteger(t) && 'type' in t) {
    bindings.unshift(args.pop());
    t = t.body;
  }
  function instantiate(u, d) {
    if (Number.isInteger(u)) {
      if (u < d) return u;
      assert(u - d < bindings.length);
      return bindings[u - d];
    }
    return 'type' in u ? lam(u.type, instantiate(u.body, d + 1)) :
      app(instantiate(u.fn, d), instantiate(u.arg, d));
  }
  t = instantiate(t, 0);
  while (args.length) t = app(t, args.pop());
  return t;
}
function* terms(n, d = 0) {
  if (n === 1) {
    for (let i = 0; i < d; i++) yield i;
    return;
  }
  for (const body of terms(n - 1, d + 1)) yield lam(B, body);
  for (let a = 1; a < n - 1; a++)
    for (const f of terms(a, d))
      for (const x of terms(n - 1 - a, d)) yield app(f, x);
}

const hide = (a, bad, t) => app(app(lam(a, I), bad), t);
const original = (n, t) => hide(B, lam(B, app(lam(arrow(right(n), B), 0), 0)), t);
const shorter = (n, t) => n === 0 ? hide(B, dup, t) :
  hide(arrow(arrow(right(n - 1), B), B), I, t);
assert.deepEqual(batch(omega), omega);
assert.equal(batch(I), null);
const delays = [0, 1, 2, 3, 4, 5, 10, 63, 128];
let count = 0;
for (let s = 2; s <= 10; s++) {
  for (const t of terms(s)) {
    count++;
    for (const delay of delays) {
      for (const wrap of [original, shorter]) {
        const u = wrap(delay, t);
        assert.deepEqual(infer(u), [delay + 5, null]);
        assert.deepEqual(batch(u), t);
        const overhead = wrap === original ? 10 : delay === 0 ? 9 : 7;
        assert.equal(size(u) - size(t), overhead);
      }
    }
  }
}
console.log({closedPayloads: count, delays, trials: 2 * count * delays.length});
console.log('Experimental only. Added term nodes excluding annotations: original 10, candidate 9 at 5 and 7 above 5.');
