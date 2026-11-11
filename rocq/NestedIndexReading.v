(** A successful N2 guard yields a hole-free closed index telescope.
    Source free variables are closed at their real depth; no statement
    relies on the legacy point interpretation of an open EFVar. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping HoleMono
  NestedIndexSyntax TelescopeAgreement.
Import ListNotations.
Unset Implicit Arguments.
Module NestedIndexReading.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Import BlockInstallation BlockPositivity.
Theorem closed:forall e names lo hi d k p,
  NestedIndexSyntax.PiFree names lo hi e->fvarRange e<=d->bvarBound e<=k->
  (forall i,i<k->~p i)->
  (forall i,i<d->~(lo<=i /\i<hi)->~p(k+(d-1-i)))->
  exists fs s,closeN d k e=B.mkPis fs(ESort s) /\
    TelescopeAgreement.NoHoles p fs /\length fs=length(fst(B.piBinders e)).
Proof.
  induction e;intros names lo hi d k p free scope bound boundfree varfree;
    try contradiction.
  - exists[],l;repeat split;reflexivity||exact I.
  - destruct free as[head tail].
    destruct(IHe2 names lo hi d(S k)(HM.shiftHole p)tail
      ltac:(cbn in scope;lia)ltac:(cbn in bound;lia))as[fs[s[body[nofree len]]]].
    + intros[|i]inside;cbn[HM.shiftHole];[tauto|apply boundfree;lia].
    + intros i inside outside;cbn[Nat.add HM.shiftHole];apply varfree;assumption.
    + exists(closeN d k e1::fs),s;split.
      * cbn[closeN B.mkPis];rewrite body;reflexivity.
      * split.
        -- split;[eapply HM.closeN_noBVar;[| |exact head|exact boundfree|exact varfree];cbn in *;lia|exact nofree].
        -- cbn[B.piBinders];destruct(B.piBinders e2)as[bs rest]eqn:parts;cbn in len|-*;rewrite len;reflexivity.
Qed.
Theorem readAt:forall e names lo hi d,
  NestedIndexSyntax.PiFree names lo hi e->fvarRange e<=d->bvarBound e=0->
  exists fs s,OpenTyping.readAt d e=B.mkPis fs(ESort s) /\
    TelescopeAgreement.NoHoles(HM.closedHoles d lo hi)fs /\
    length fs=length(fst(B.piBinders e)).
Proof.
  intros e names lo hi d free scope bound;apply(closed e names lo hi d 0(HM.closedHoles d lo hi));
    try assumption;try lia.
  intros i inside outside;unfold HM.closedHoles;cbn;intros[_[lower upper]];apply outside;split;lia.
Qed.
Theorem checked:forall ctx hi key ni ty d,
  nestInstType ctx hi key=ret(ni,ty)->fvarRange ty<=d->bvarBound ty=0->
  exists fs s,OpenTyping.readAt d ty=B.mkPis fs(ESort s) /\
    TelescopeAgreement.NoHoles(HM.closedHoles d(ctxNumParams ctx)hi)fs /\length fs=ni.
Proof.
  intros ctx hi key ni ty d run scope bound.
  destruct(NestedIndexSyntax.checked ctx hi key ni ty run)
    as[cv[caps[s[lookup[arity[strip[body[sort[count[free level]]]]]]]]]].
  destruct(readAt ty(ctxNames ctx)(ctxNumParams ctx)hi d free scope bound)as[fs[t[shape[holes len]]]].
  exists fs,t;split;[exact shape|split;[exact holes|rewrite count;exact len]].
Qed.
End NestedIndexReading.
Print Assumptions NestedIndexReading.checked.
