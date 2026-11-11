(** Semantic application and index-domain transport along the actual full nested field path. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc NestedFieldLeaf.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFieldPathReading.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem apply_path:forall ctx prog dep nf ds leaf,NestedFieldLeaf.Path ctx prog dep nf ds leaf->
  forall rho f,TypeAt cval env phi rho dep nf->f ∈ˢ interp cval env phi rho(readAt dep nf)->
  forall ys,HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep ds)ys->
  TypeAt cval env phi(HoleMonotonicity.consList ys rho)(dep+length ds)leaf /\
  SpineModel.apps f ys ∈ˢ interp cval env phi(HoleMonotonicity.consList ys rho)(readAt(dep+length ds)leaf).
Proof.
  intros ctx prog dep nf ds leaf hp;induction hp;intros rho f ht hf[|y ys]hy;
    cbn[FlatTelescopeAccessibility.readFields HoleMonotonicity.SpineFit]in hy;try contradiction.
  - cbn[HoleMonotonicity.consList SpineModel.apps];rewrite Nat.add_0_r;auto.
  - destruct hy as[hy hys];destruct ht as[hw ht].
    cbn[readAt closeN WellDenoted]in hw;destruct hw as[hwa[hta[hwb htb]]].
    assert(hclosed:closeN dep 1(abstract1 nf dep 0)=readAt(S dep)nf).
    { apply closeN_abstract1;exact(proj1 H1). }
    rewrite hclosed in hwb,htb.
    assert(hnf:TypeAt cval env phi(push y rho)(S dep)nf)by(split;[apply hwb|apply htb];exact hy).
    change(f ∈ˢ piV(interp cval env phi rho(readAt dep a))(fun x=>interp cval env phi(push x rho)(closeN dep 1(abstract1 nf dep 0))))in hf.
    rewrite hclosed in hf.
    pose proof(@app_mem_piV V ST _ f y _ hf hy)as hfy.
    cbn[HoleMonotonicity.consList SpineModel.apps length];replace(dep+S(length ds))with(S dep+length ds)by lia.
    exact(IHhp(push y rho)(app f y)hnf hfy ys hys).
Qed.
Theorem fit_congr:forall ctx prog dep nf ds leaf,NestedFieldLeaf.Path ctx prog dep nf ds leaf->hiAt ctx(length prog)<=dep->
  forall rho rho',HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles dep(ctxNumParams ctx)(hiAt ctx(length prog)))rho rho'->
  forall ys,HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep ds)ys->
    HoleMonotonicity.SpineFit cval env phi rho'(FlatTelescopeAccessibility.readFields dep ds)ys.
Proof.
  intros ctx prog dep nf ds leaf hp;induction hp;intros hdep rho rho' hr[|y ys]hy;
    cbn[FlatTelescopeAccessibility.readFields HoleMonotonicity.SpineFit]in *;try contradiction;[exact I|].
  destruct hy as[hy hys];split.
  - assert(he:interp cval env phi rho(readAt dep a)=interp cval env phi rho'(readAt dep a)).
    { eapply HoleMonotonicity.interp_noBVar;[|exact hr].
      eapply HoleMonotonicity.readAt_noBVar;[exact(proj1 H0)|exact(proj2 H0)|exact H2]. }
    rewrite <-he;exact hy.
  - apply(IHhp ltac:(lia)(push y rho)(push y rho'));[|exact hys].
    intros[|i]hn;[reflexivity|apply hr;intro hold;apply hn;unfold HoleMonotonicity.closedHoles in *;simpl in *;lia].
Qed.
End Reading.
End NestedFieldPathReading.
Print Assumptions NestedFieldPathReading.apply_path.
Print Assumptions NestedFieldPathReading.fit_congr.
