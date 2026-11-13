(** Finite stamped-memo probing from MemoLib. The decreasing budget is the
    actual unsigned slot count minus the actual unsigned step counter. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaProbe AguaLArenaMemoLayout.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaProbe AguaLArenaMemoLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoProbe.
Definition memoProbeWord sl b j offset := getD (W 0) sl (U (add (mul (add b j) (W 4)) offset)).
Definition memoProbeMatch sl k1 k2 b j := eqb (memoProbeWord sl b j (W 1)) k1 && eqb (memoProbeWord sl b j (W 2)) k2.
Fixpoint memoProbeFuel fuel sl k1 k2 e b n j d := match fuel with
| O=>[]
| Datatypes.S fuel=>if U d<?U n then
    if eqb (memoProbeWord sl b j (W 0)) e then
      if memoProbeMatch sl k1 k2 b j then [W 1;add b j;d]
      else memoProbeFuel fuel sl k1 k2 e b n (probeNext n j) (add d (W 1))
    else [W 0;add b j;d]
  else []
end.
Definition memoProbe sl k1 k2 e b n j d := memoProbeFuel (Z.to_nat (U n-U d)) sl k1 k2 e b n j d.
Local Opaque U W add mul eqb getD.
Theorem memo_probe_equation sl k1 k2 e b n j d : memoProbe sl k1 k2 e b n j d=
  if U d<?U n then
    if eqb (memoProbeWord sl b j (W 0)) e then
      if memoProbeMatch sl k1 k2 b j then [W 1;add b j;d]
      else memoProbe sl k1 k2 e b n (probeNext n j) (add d (W 1))
    else [W 0;add b j;d]
  else [].
Proof.
  unfold memoProbe;destruct (U d<?U n) eqn:Less.
  - rewrite probe_budget_next by (apply Z.ltb_lt;exact Less);cbn [memoProbeFuel];rewrite Less;reflexivity.
  - apply Z.ltb_ge in Less;replace (Z.to_nat (U n-U d)) with 0%nat by lia;reflexivity.
Qed.
Theorem memo_probe_full sl k1 k2 e b n j d : U n<=U d -> memoProbe sl k1 k2 e b n j d=[].
Proof. intro Full;rewrite memo_probe_equation,(proj2 (Z.ltb_ge _ _) Full);reflexivity. Qed.
Theorem memo_probe_outcome sl k1 k2 e b n j d :
  memoProbe sl k1 k2 e b n j d=[] \/
  exists slot steps,memoProbe sl k1 k2 e b n j d=[W 0;slot;steps] \/
    memoProbe sl k1 k2 e b n j d=[W 1;slot;steps].
Proof.
  unfold memoProbe;generalize (Z.to_nat (U n-U d));intro fuel;revert j d;induction fuel as [|fuel IH];intros j d;[left;reflexivity|].
  cbn [memoProbeFuel];destruct (U d<?U n);[|left;reflexivity].
  destruct (eqb (memoProbeWord sl b j (W 0)) e);[|right;exists (add b j),d;left;reflexivity].
  destruct (memoProbeMatch sl k1 k2 b j);[right;exists (add b j),d;right;reflexivity|apply IH].
Qed.
Print Assumptions memo_probe_equation.
Print Assumptions memo_probe_outcome.
End AguaLArenaMemoProbe.
