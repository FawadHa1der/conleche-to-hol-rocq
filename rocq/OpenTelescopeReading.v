(** Exact source openPisAtFvars and ihParts applications. These proofs use
    the computed opener list, avoiding any choice of a telescope witness. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping FlatPosMono
  HoleMono FlatTeleAcc U4Slots FieldInvariants InductiveValues.
Import ListNotations.
Unset Implicit Arguments.
Module OpenTelescopeReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono.
Theorem fields_scoped:forall n e dep fvs leaf,openPisAtFvars n e dep=Some(fvs,leaf)->Scoped dep e->
  length fvs=n /\ ConstructorU4Slots.FieldsScoped dep(map fvarTypeD fvs) /\ Scoped(dep+n)leaf.
Proof.
  induction n;intros e dep fvs leaf ho hs;cbn[openPisAtFvars]in ho.
  - inversion ho;subst;cbn[map ConstructorU4Slots.FieldsScoped];rewrite Nat.add_0_r;auto.
  - destruct e;try discriminate;
      destruct(openPisAtFvars n(instantiate1 e2(EFVar dep e1)0)(S dep))as[[vs tail]|]eqn:ht;try discriminate.
    inversion ho;subst fvs leaf;destruct(IHn _ _ _ _ ht(scoped_open_body dep e1 e2 hs))as[hlen[hfields hleaf]].
    cbn[length map fvarTypeD ConstructorU4Slots.FieldsScoped];split;[lia|split;[split;[|exact hfields]|]].
    + destruct hs;unfold Scoped;simpl in *;lia.
    + replace(dep+S n)with(S dep+n)by lia;exact hleaf.
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem type_read:forall n e dep fvs leaf,openPisAtFvars n e dep=Some(fvs,leaf)->Scoped dep e->forall rho,
  interp cval env phi rho(readAt dep e)=
  InductiveValues.piFields C M H cval env phi rho(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))
    (fun s=>interp cval env phi s(readAt(dep+n)leaf)).
Proof.
  intros n e dep fvs leaf ho hs rho;destruct(fields_scoped n e dep fvs leaf ho hs)as[hlen[hfields hleaf]].
  rewrite <-(open_close_telescope n e dep fvs leaf(proj1 hs)(proj2 hs)ho),ConstructorU4Slots.closeN_telescope;
    [rewrite length_map,hlen;symmetry;apply InductiveValues.piFields_interp|exact hfields|rewrite length_map,hlen;exact(proj1 hleaf)].
Qed.
Theorem apply_open:forall n e dep fvs leaf,openPisAtFvars n e dep=Some(fvs,leaf)->Scoped dep e->
  forall rho f,TypeAt cval env phi rho dep e->f ∈ˢ interp cval env phi rho(readAt dep e)->forall ys,
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))ys->
  TypeAt cval env phi(HoleMonotonicity.consList ys rho)(dep+n)leaf /\
  SpineModel.apps f ys ∈ˢ interp cval env phi(HoleMonotonicity.consList ys rho)(readAt(dep+n)leaf).
Proof.
  induction n;intros e dep fvs leaf ho hs rho f ht hf ys hy;cbn[openPisAtFvars]in ho.
  - inversion ho;subst;destruct ys;[|contradiction];cbn[HoleMonotonicity.consList SpineModel.apps];rewrite Nat.add_0_r;auto.
  - destruct e;try discriminate;
      destruct(openPisAtFvars n(instantiate1 e2(EFVar dep e1)0)(S dep))as[[vs tail]|]eqn:hop;try discriminate.
    inversion ho;subst fvs leaf;destruct ys as[|y ys];[contradiction|].
    cbn[map fvarTypeD FlatTelescopeAccessibility.readFields HoleMonotonicity.SpineFit]in hy;destruct hy as[hy hys].
    assert(hclosed:readAt(S dep)(instantiate1 e2(EFVar dep e1)0)=closeN dep 1 e2).
    { apply closeN_open_binder;destruct hs;simpl in *;lia. }
    destruct ht as[hw ht];cbn[readAt closeN WellDenoted]in hw;destruct hw as[hwa[hta[hwb htb]]].
    assert(hbody:TypeAt cval env phi(push y rho)(S dep)(instantiate1 e2(EFVar dep e1)0)).
    { unfold TypeAt;rewrite hclosed;split;[apply hwb|apply htb];exact hy. }
    assert(hval:app f y ∈ˢ interp cval env phi(push y rho)(readAt(S dep)(instantiate1 e2(EFVar dep e1)0))).
    { rewrite hclosed;exact(@app_mem_piV V ST _ f y(fun z=>interp cval env phi(push z rho)(closeN dep 1 e2))hf hy). }
    cbn[HoleMonotonicity.consList SpineModel.apps];replace(dep+S n)with(S dep+n)by lia.
    exact(IHn _ _ _ _ hop(scoped_open_body dep e1 e2 hs)(push y rho)(app f y)hbody hval ys hys).
Qed.
Theorem ihParts_apply:forall g t tele w dep fvs indices,ihParts g t tele w dep=Some(fvs,indices)->Scoped dep w->
  exists leaf,openPisAtFvars tele w dep=Some(fvs,leaf) /\
    indices=skipn(majorNumParams(nth t(genClasses g)defaultMajor))(getAppArgs leaf) /\
    forall rho f,TypeAt cval env phi rho dep w->f ∈ˢ interp cval env phi rho(readAt dep w)->forall ys,
    HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))ys->
    TypeAt cval env phi(HoleMonotonicity.consList ys rho)(dep+tele)leaf /\
    SpineModel.apps f ys ∈ˢ interp cval env phi(HoleMonotonicity.consList ys rho)(readAt(dep+tele)leaf).
Proof.
  intros g t tele w dep fvs indices hi hs;unfold ihParts in hi;
    destruct(openPisAtFvars tele w dep)as[[vs leaf]|]eqn:ho;try discriminate;inversion hi;subst.
  exists leaf;split;[reflexivity|split;[reflexivity|]].
  exact(apply_open tele w dep fvs leaf ho hs).
Qed.
End Reading.
End OpenTelescopeReading.
Print Assumptions OpenTelescopeReading.ihParts_apply.
