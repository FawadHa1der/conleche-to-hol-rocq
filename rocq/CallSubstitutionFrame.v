(** wStar agreement for the actual call substitution. Only parameters,
    prior constructor fields and the outer valuation survive off holes;
    all three are calculated from the rule's complete argument list. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  BlockRecursor OpenTyping HoleMono BlockParameterValues CtorReturn CallSubstitutionSyntax CallSubstitutionReading.
Import ListNotations.
Unset Implicit Arguments.
Module CallSubstitutionFrame.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping CallSubstitutionSyntax.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem agreement:forall np hi i rp B s(xs fs:list V),
  B=rp+length fs->length xs=rp->np<=rp->i<=length fs->np<=hi->
  (forall v,v<np->exists ty,s v=EFVar v ty)->
  (forall j,j<i->exists ty,s(hi+j)=EFVar(rp+j)ty)->forall base sigma,
  (forall v,v<np->sigma(hi-1-v)=nth v xs(P.pt C M))->
  (forall q,sigma(q+hi)=base q)->
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles(hi+i)np hi)
    (CallSubstitutionReading.frame cval env phi(hi+i)B s(HoleMonotonicity.consList(xs++fs)base))
    (HoleMonotonicity.consList(firstn i fs)sigma).
Proof.
  intros np hi i rp B s xs fs total prefix params fields holes param_images field_images base sigma param_values tail p outside.
  assert(all:length(xs++fs)=B)by(rewrite length_app,prefix;exact(eq_sym total)).
  assert(take:length(firstn i fs)=i)by(rewrite firstn_length,Nat.min_l;auto).
  unfold CallSubstitutionReading.frame;destruct(p<?hi+i)eqn:inside.
  - apply Nat.ltb_lt in inside;set(v:=hi+i-1-p).
    destruct(Nat.lt_ge_cases v np)as[parameter|after].
    + destruct(param_images v parameter)as[ty image];rewrite image;cbn[readAt closeN interp].
      replace(0+(B-1-v))with(length(xs++fs)-1-v)by lia.
      rewrite(BlockParameterValues.consList_nth V(xs++fs)base(P.pt C M)v ltac:(rewrite all;lia)).
      rewrite app_nth1 by lia.
      rewrite ConstructorReturnReading.consList_high by(rewrite take;unfold v in *;lia).
      rewrite take;replace(p-i)with(hi-1-v)by(unfold v;lia);symmetry;apply param_values;exact parameter.
    + assert(past:hi<=v).
      { destruct(Nat.le_gt_cases hi v);[assumption|exfalso;apply outside;unfold HoleMonotonicity.closedHoles;fold v;auto]. }
      assert(field:v-hi<i)by(unfold v;lia).
      replace v with(hi+(v-hi))at 1 by lia;destruct(field_images(v-hi)field)as[ty image];rewrite image.
      cbn[readAt closeN interp];replace(0+(B-1-(rp+(v-hi))))with(length(xs++fs)-1-(rp+(v-hi)))by lia.
      rewrite(BlockParameterValues.consList_nth V(xs++fs)base(P.pt C M)(rp+(v-hi))ltac:(rewrite all;lia)).
      rewrite app_nth2 by lia;rewrite prefix;replace(rp+(v-hi)-rp)with(v-hi)by lia.
      replace p with(length(firstn i fs)-1-(v-hi))by(rewrite take;unfold v;lia).
      rewrite(BlockParameterValues.consList_nth V(firstn i fs)sigma(P.pt C M)(v-hi)ltac:(rewrite take;exact field)).
      rewrite nth_firstn;assert((v-hi<?i)=true)by(apply Nat.ltb_lt;exact field);rewrite H0;reflexivity.
  - apply Nat.ltb_ge in inside;rewrite ConstructorReturnReading.consList_high by lia.
    rewrite all;replace(B+p-(hi+i)-B)with(p-(hi+i))by lia.
    rewrite ConstructorReturnReading.consList_high by(rewrite take;lia);rewrite take.
    replace(p-i)with((p-(hi+i))+hi)by lia;rewrite tail;reflexivity.
Qed.
Theorem actual:forall ctx prog i rp fvs(xs fs:list V),
  length xs=rp->ctxNumParams ctx<=rp->length fs=length fvs->i<=length fvs->
  (forall j,j<length fvs->exists ty,nth_error fvs j=Some(EFVar(rp+j)ty))->forall base sigma,
  (forall v,v<ctxNumParams ctx->sigma(hiAt ctx(length prog)-1-v)=nth v xs(P.pt C M))->
  (forall q,sigma(q+hiAt ctx(length prog))=base q)->
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles(hiAt ctx(length prog)+i)(ctxNumParams ctx)(hiAt ctx(length prog)))
    (CallSubstitutionReading.frame cval env phi(hiAt ctx(length prog)+i)(rp+length fvs)(callSubst ctx prog fvs)
      (HoleMonotonicity.consList(xs++fs)base))(HoleMonotonicity.consList(firstn i fs)sigma).
Proof.
  intros ctx prog i rp fvs xs fs prefix params count fields vars base sigma param_values tail.
  apply(agreement(ctxNumParams ctx)(hiAt ctx(length prog))i rp(rp+length fvs)(callSubst ctx prog fvs)xs fs);
    try assumption;try lia;try(unfold hiAt;lia).
  - intros v low;unfold callSubst;assert((v<?ctxNumParams ctx)=true)by(apply Nat.ltb_lt;exact low);rewrite H0;eexists;reflexivity.
  - intros j before;destruct(vars j ltac:(lia))as[ty found];exists ty;unfold callSubst.
    assert((hiAt ctx(length prog)+j<?ctxNumParams ctx)=false)by(apply Nat.ltb_ge;unfold hiAt;lia).
    assert((hiAt ctx(length prog)+j<?hiAt ctx(length prog))=false)by(apply Nat.ltb_ge;lia).
    rewrite H0,H1;replace(hiAt ctx(length prog)+j-hiAt ctx(length prog))with j by lia.
    exact(nth_error_nth fvs j defaultExpr found).
Qed.
End Frame.
End CallSubstitutionFrame.
Print Assumptions CallSubstitutionFrame.actual.
