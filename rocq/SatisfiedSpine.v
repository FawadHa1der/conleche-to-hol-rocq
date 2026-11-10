(** A satisfied source context is exactly a fitting ordered parameter
    spine over its remaining environment. The reconstruction is pointwise,
    so no functional-extensionality axiom is needed. This is the bridge
    from the stored LFP clause's reversed-context premise to the checked
    former/constructor value theorems' explicit parameter spines. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics HoleMono.
Import ListNotations.
Unset Implicit Arguments.
Module SatisfiedSpine.
Module HM:=HoleMonotonicity.
Section Spine.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma append:forall fs xs rho,HM.SpineFit cval env phi rho fs xs->forall gs ys,
  HM.SpineFit cval env phi(HM.consList xs rho)gs ys->
  HM.SpineFit cval env phi rho(fs++gs)(xs++ys).
Proof.
  induction fs as[|f fs ih];intros[|x xs]rho hf gs ys hg;cbn[HM.SpineFit]in hf;try contradiction.
  - exact hg.
  - destruct hf as[hx hxs];split;[exact hx|exact(ih xs(push x rho)hxs gs ys hg)].
Qed.
Lemma consList_append:forall(xs ys:list V)rho i,
  HM.consList(xs++ys)rho i=HM.consList ys(HM.consList xs rho)i.
Proof. induction xs;intros;[reflexivity|cbn[List.app HM.consList];apply IHxs]. Qed.
Lemma length:forall fs xs rho,HM.SpineFit cval env phi rho fs xs->List.length xs=List.length fs.
Proof.
  induction fs as[|f fs ih];intros[|x xs]rho hf;cbn[HM.SpineFit]in hf;try contradiction;[reflexivity|].
  cbn[List.length];f_equal;exact(ih xs(push x rho)(proj2 hf)).
Qed.
Theorem context:forall gamma rho,Sat cval env phi gamma rho->exists xs base,
  HM.SpineFit cval env phi base(rev gamma)xs /\forall i,HM.consList xs base i=rho i.
Proof.
  induction gamma as[|A gamma ih];intros rho hs.
  - exists[],rho;split;[exact I|reflexivity].
  - cbn[Sat]in hs;destruct hs as[ht[hw[hA hx]]].
    destruct(ih(shiftE 1 0 rho)ht)as[xs[base[hfit he]]].
    exists(xs++[rho 0]),base;split.
    + cbn[rev];apply(append(rev gamma)xs base hfit[A][rho 0]);split;[|exact I].
      rewrite(interp_ext cval env phi A he);exact hx.
    + intro i;rewrite consList_append;cbn[HM.consList].
      destruct i as[|i];[reflexivity|cbn[push];rewrite he;unfold shiftE;cbn[Nat.ltb];rewrite Nat.add_1_r;reflexivity].
Qed.
Theorem telescope:forall fs rho,Sat cval env phi(rev fs)rho->exists xs base,
  HM.SpineFit cval env phi base fs xs /\List.length xs=List.length fs /\
  forall i,HM.consList xs base i=rho i.
Proof.
  intros fs rho hs;destruct(context(rev fs)rho hs)as[xs[base[hfit he]]];rewrite rev_involutive in hfit.
  exists xs,base;split;[exact hfit|split;[exact(length fs xs base hfit)|exact he]].
Qed.
End Spine.
End SatisfiedSpine.
Print Assumptions SatisfiedSpine.telescope.
