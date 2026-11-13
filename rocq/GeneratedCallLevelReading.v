(** Actual generated IH rows respect pointwise universe assignments.
    The same finite row and argument witnesses are retained. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  HoleMono HoleFrame GeneratedCallData UnionRec.
Unset Implicit Arguments.
Module GeneratedCallLevelReading.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi psi:Name->nat)
  (point point':nat->list V->V)(base:nat->V).
Hypothesis values:forall n a b,(forall k,a k=b k)->cval n a=cval n b.
Hypothesis equal:forall n,phi n=psi n.
Hypothesis points:forall c xs,point c xs=point' c xs.
Lemma spine:forall fs rho xs,HoleMonotonicity.SpineFit cval env phi rho fs xs<->
  HoleMonotonicity.SpineFit cval env psi rho fs xs.
Proof.
  induction fs;intros rho[|x xs];cbn[HoleMonotonicity.SpineFit];try tauto.
  rewrite(interp_phi_congr cval values env phi psi a rho equal),IHfs;reflexivity.
Qed.
Theorem hole:forall fs rho g g',
  (forall xs,HoleMonotonicity.SpineFit cval env phi rho fs xs->g xs=g' xs)->
  MemberHoleFrames.holeFam C M H cval env phi rho fs g=
  MemberHoleFrames.holeFam C M H cval env psi rho fs g'.
Proof.
  induction fs as[|f fs ih];intros rho g g' same;[apply(same nil I)|].
  cbn[MemberHoleFrames.holeFam].
  pose proof(interp_phi_congr cval values env phi psi f rho equal)as read.
  unfold ST in read;rewrite <-read;apply lamV_congr;intros x member.
  apply ih;intros xs fit;apply same;split;assumption.
Qed.
Theorem target:forall q prefix fields args,
  GeneratedCallData.targetValue C M H cval env phi point base q prefix fields args=
  GeneratedCallData.targetValue C M H cval env psi point' base q prefix fields args.
Proof.
  intros;unfold GeneratedCallData.targetValue.
  apply(f_equal2(UnionRecursion.tagged C M(GeneratedCallData.callee q))).
  - etransitivity;[apply points|].
    apply f_equal;apply map_ext;intro e;exact(interp_phi_congr cval values env phi psi e _ equal).
  - exact(interp_phi_congr cval values env phi psi(GeneratedCallData.applied q)_ equal).
Qed.
Theorem calls:forall data prefix c j fields u,
  GeneratedCallData.Calls C M H cval env phi point base data prefix c j fields u<->
  GeneratedCallData.Calls C M H cval env psi point' base data prefix c j fields u.
Proof.
  intros;unfold GeneratedCallData.Calls;split;intros[q[member[args[fit value]]]];
    exists q;split;[exact member| |exact member|];exists args;split.
  - exact(proj1(spine _ _ _)fit).
  - rewrite <-target;exact value.
  - exact(proj2(spine _ _ _)fit).
  - rewrite target;exact value.
Qed.
End Reading.
End GeneratedCallLevelReading.
Print Assumptions GeneratedCallLevelReading.calls.
