(** Raw constructor well-denotation supplies actual field domain typing
    along a fitting payload, including proof-valued fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts HoleMono.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRawTelescope.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Section Fields.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Fixpoint Good(fs:list Expr)(rho:nat->V):Prop:=match fs with
  | []=>True
  | f::fs=>WellDenoted cval env phi rho f /\IsTy(interp cval env phi rho f) /\
    forall x,x ∈ˢ interp cval env phi rho f->Good fs(push x rho) end.
Theorem good:forall fs tail rho,WellDenoted cval env phi rho(B.mkPis fs tail)->Good fs rho.
Proof.
  induction fs;intros tail rho hw;[exact I|].
  cbn[B.mkPis WellDenoted]in hw;destruct hw as[hwa[hta[hwb htb]]].
  split;[exact hwa|split;[exact hta|intros x hx;apply(IHfs tail);exact(hwb x hx)]].
Qed.
Theorem tail:forall fs body rho xs,WellDenoted cval env phi rho(B.mkPis fs body)->
  HM.SpineFit cval env phi rho fs xs->WellDenoted cval env phi(HM.consList xs rho)body.
Proof.
  induction fs;intros body rho[|x xs]hw hx;cbn[HM.SpineFit]in hx;try contradiction;[exact hw|].
  destruct hx as[hx hxs];cbn[B.mkPis WellDenoted]in hw;destruct hw as[hwa[hta[hwb htb]]].
  exact(IHfs body(push x rho)xs(hwb x hx)hxs).
Qed.
Theorem constructor:forall np nf cty pds body fs leaf rho ps,
  B.stripPis np cty=Some(pds,body)->B.stripPis nf body=Some(fs,leaf)->
  WellDenoted cval env phi rho cty->HM.SpineFit cval env phi rho pds ps->Good fs(HM.consList ps rho).
Proof.
  intros np nf cty pds body fs leaf rho ps hp hf hw hps.
  destruct(B.stripPis_rebuild _ _ _ _ hp)as[hl <-].
  pose proof(tail pds body rho ps hw hps)as hb.
  destruct(B.stripPis_rebuild _ _ _ _ hf)as[hn <-];exact(good fs leaf _ hb).
Qed.
Theorem selected:forall fs rho xs,Good fs rho->HM.SpineFit cval env phi rho fs xs->forall i f x,
  nth_error fs i=Some f->nth_error xs i=Some x->
  let frame:=HM.consList(firstn i xs)rho in
  WellDenoted cval env phi frame f /\IsTy(interp cval env phi frame f) /\x ∈ˢ interp cval env phi frame f.
Proof.
  induction fs as[|f fs ih];intros rho[|x xs]hg hx i g y hf hy;try discriminate;
    cbn[HM.SpineFit]in hx;try contradiction;try solve[destruct i;discriminate].
  destruct hg as[hw[ht hg]];destruct hx as[hm hx];destruct i;cbn[nth_error]in hf,hy.
  - inversion hf;inversion hy;subst;exact(conj hw(conj ht hm)).
  - exact(ih(push x rho)xs(hg x hm)hx i g y hf hy).
Qed.
End Fields.
End SourceRawTelescope.
Print Assumptions SourceRawTelescope.constructor.
Print Assumptions SourceRawTelescope.selected.
