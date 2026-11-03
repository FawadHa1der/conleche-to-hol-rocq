(** The source generator's closeLams is the actual semantic curried
    function. Rule decomposition below comes from classGenRule's run,
    including its computed induction-hypothesis list. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping FlatPosMono
  HoleMono HoleFrame FlatTeleAcc U4Slots.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedLambdaReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono.
Fixpoint lamNest fs body:=match fs with []=>body|f::fs=>ELam f(lamNest fs body)end.
Lemma closeLams_fvarRange:forall fs dep body,ConstructorU4Slots.FieldsScoped dep fs->fvarRange body<=dep+length fs->
  fvarRange(closeLams fs dep body)<=dep.
Proof.
  induction fs as[|f fs ih];intros dep body hf hb;simpl in *;[lia|].
  destruct hf as[[hff hfb]hf];apply Nat.max_lub;[exact hff|].
  apply ConstructorU4Slots.abstract1_range;apply ih;[exact hf|lia].
Qed.
Theorem closeN_lams:forall fs dep body,ConstructorU4Slots.FieldsScoped dep fs->fvarRange body<=dep+length fs->
  readAt dep(closeLams fs dep body)=lamNest(FlatTelescopeAccessibility.readFields dep fs)(readAt(dep+length fs)body).
Proof.
  induction fs as[|f fs ih];intros dep body hf hb;[simpl;rewrite Nat.add_0_r;reflexivity|].
  destruct hf as[hf hfs];cbn[closeLams readAt closeN FlatTelescopeAccessibility.readFields lamNest].
  rewrite(closeN_abstract1(closeLams fs(S dep)body)dep 0).
  - change(ELam(readAt dep f)(readAt(S dep)(closeLams fs(S dep)body))=
      ELam(readAt dep f)(lamNest(FlatTelescopeAccessibility.readFields(S dep)fs)(readAt(dep+S(length fs))body))).
    rewrite(ih(S dep)body hfs ltac:(simpl in hb;lia));replace(S dep+length fs)with(dep+S(length fs))by lia;reflexivity.
  - apply closeLams_fvarRange;[exact hfs|simpl in hb;lia].
Qed.
Definition ihGenerate g recOf rlvls x fvs ws pvars rp i:=
  match nth i(ctorKinds x)FieldOrdinary with
  |FieldOrdinary=>Some None
  |FieldRecursive t tele=>
    q <~ ihParts g t tele(nth i ws defaultExpr)(rp+ctorNumFields x);;
    r <~ recOf t;;
    Some(Some(closeLams(map fvarTypeD(fst q))(rp+ctorNumFields x)
      (mkAppN(EConst r rlvls)(pvars++snd q++[mkAppN(nth i fvs defaultExpr)(fst q)]))))end.
Definition prefixVars g rp:=map(fun i=>if i <? genNumParams g then nth i(genParams g)defaultExpr else slotVar g(i-genNumParams g))(seq 0 rp).
Lemma combine_slots:forall(slots:list ClassSlot)base i s,
  In(i,s)(combine(seq base(length slots))slots)->base<=i /\ nth_error slots(i-base)=Some s.
Proof.
  induction slots as[|a slots ih];intros base i s hin;simpl in hin;[contradiction|].
  destruct hin as[he|hin].
  - inversion he;subst;split;[lia|rewrite Nat.sub_diag;reflexivity].
  - destruct(ih(S base)i s hin)as[hb hn];split;[lia|replace(i-base)with(S(i-S base))by lia;exact hn].
Qed.
Theorem generated_parts:forall g recOf rlvls c x rhs,classGenRule g recOf rlvls c x=Some rhs->
  exists s fvs ws ihs,
    openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,s) /\
    targetPiDomsWith fvs(ctorWalked x)=Some ws /\
    optionFilterMapM(ihGenerate g recOf rlvls x fvs ws(prefixVars g(length(genPrefix g)))(length(genPrefix g)))(seq 0(ctorNumFields x))=Some ihs /\
    exists slot ihmeta,nth_error(genSlots g)slot=Some(Minor c(cv_name(ctorVal x))ihmeta) /\
      rhs=closeLams(genPrefix g++map fvarTypeD fvs)0(mkAppN(slotVar g slot)(fvs++ihs)).
Proof.
  intros g recOf rlvls c x rhs hr;unfold classGenRule in hr.
  destruct(find _ _)as[[slot info]|]eqn:hslot;try discriminate;cbn[optionBind fst snd]in hr.
  destruct(openPisAtFvars _ _ _)as[[fvs tail]|]eqn:hopen;try discriminate;cbn[optionBind fst snd]in hr.
  destruct(targetPiDomsWith _ _)as[ws|]eqn:hws;try discriminate;cbn[optionBind]in hr.
  change (optionBind
    (optionFilterMapM (ihGenerate g recOf rlvls x fvs ws (prefixVars g (length (genPrefix g))) (length (genPrefix g))) (seq 0 (ctorNumFields x)))
    (fun ihs => Some (closeLams (genPrefix g ++ map fvarTypeD fvs) 0 (mkAppN (slotVar g slot) (fvs ++ ihs)))) = Some rhs) in hr.
  destruct(optionFilterMapM _ _)as[ihs|]eqn:hihs;try discriminate;inversion hr;subst rhs.
  exists tail,fvs,ws,ihs;split;[reflexivity|split;[exact hws|split;[exact hihs|]]].
  apply find_some in hslot as[hin hminor];destruct info as[key|cls ctor ihmeta];[discriminate|].
  apply andb_true_iff in hminor as[hc hctor];apply Nat.eqb_eq in hc;apply Name_eqb_eq in hctor;subst cls ctor.
  exists slot,ihmeta;split;[|reflexivity].
  pose proof(proj2(combine_slots(genSlots g)0 slot(Minor c(cv_name(ctorVal x))ihmeta)hin))as hs;
    rewrite Nat.sub_0_r in hs;exact hs.
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem lamNest_read:forall fs rho body,
  interp cval env phi rho(lamNest fs body)=MemberHoleFrames.holeFam C M H cval env phi rho fs
    (fun xs=>interp cval env phi(HoleMonotonicity.consList xs rho)body).
Proof.
  induction fs as[|f fs ih];intros rho body;[reflexivity|].
  cbn[lamNest interp MemberHoleFrames.holeFam];apply lamV_congr;intros x hx;apply ih.
Qed.
Theorem closeLams_read:forall fs dep body,ConstructorU4Slots.FieldsScoped dep fs->fvarRange body<=dep+length fs->forall rho,
  interp cval env phi rho(readAt dep(closeLams fs dep body))=
  MemberHoleFrames.holeFam C M H cval env phi rho(FlatTelescopeAccessibility.readFields dep fs)
    (fun xs=>interp cval env phi(HoleMonotonicity.consList xs rho)(readAt(dep+length fs)body)).
Proof. intros;rewrite closeN_lams by assumption;apply lamNest_read. Qed.
Theorem closeLams_app:forall fs dep body,ConstructorU4Slots.FieldsScoped dep fs->fvarRange body<=dep+length fs->forall rho xs,
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep fs)xs->
  SpineModel.apps(interp cval env phi rho(readAt dep(closeLams fs dep body)))xs=
    interp cval env phi(HoleMonotonicity.consList xs rho)(readAt(dep+length fs)body).
Proof.
  intros fs dep body hf hb rho xs hx;rewrite closeLams_read by assumption.
  exact(MemberHoleFrames.holeFam_app C M H cval env phi(FlatTelescopeAccessibility.readFields dep fs)rho xs
    (fun vs=>interp cval env phi(HoleMonotonicity.consList vs rho)(readAt(dep+length fs)body))hx).
Qed.
Theorem rule_app:forall g slot fvs ihs rhs,
  rhs=closeLams(genPrefix g++map fvarTypeD fvs)0(mkAppN(slotVar g slot)(fvs++ihs))->hasFvar rhs=false->
  ConstructorU4Slots.FieldsScoped 0(genPrefix g++map fvarTypeD fvs)->
  fvarRange(mkAppN(slotVar g slot)(fvs++ihs))<=length(genPrefix g++map fvarTypeD fvs)->forall rho xs,
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields 0(genPrefix g++map fvarTypeD fvs))xs->
  let depth:=length(genPrefix g++map fvarTypeD fvs)in let sigma:=HoleMonotonicity.consList xs rho in
  SpineModel.apps(interp cval env phi rho rhs)xs=
    SpineModel.apps(interp cval env phi sigma(readAt depth(slotVar g slot)))
      (map(fun e=>interp cval env phi sigma(readAt depth e))fvs++map(fun e=>interp cval env phi sigma(readAt depth e))ihs).
Proof.
  intros g slot fvs ihs rhs hr hclosed hs hb rho xs hx;subst rhs.
  pose proof(closeLams_app _ 0 _ hs hb rho xs hx)as he.
  unfold readAt in he at 1;rewrite closeN_of_no_fvar in he by exact hclosed.
  rewrite he;unfold readAt;rewrite closeN_mkAppN,SpineModel.interp_apps,!map_app;rewrite !map_map;reflexivity.
Qed.
End Reading.
End GeneratedLambdaReading.
Print Assumptions GeneratedLambdaReading.rule_app.
