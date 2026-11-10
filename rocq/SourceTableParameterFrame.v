(** The actual generated parameter expressions select the original
    parameter values from the receiver-plus-reversed-parameters frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockTail HoleMono
  SourceBulkReading SourceProjectionReading BlockParameterValues FormerReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTableParameterFrame.
Import UniformBlockInstall.
Section Frame.
Context{V:Type}{ST:SetTheory V}.
Lemma prefix_append:forall(xs ys:list V)rho,
  SourceBulkReading.prefix(xs++ys)rho=SourceBulkReading.prefix xs(SourceBulkReading.prefix ys rho).
Proof.
  intros xs;induction xs as[|x xs ih];intros ys rho;[reflexivity|].
  change(push x(SourceBulkReading.prefix(xs++ys)rho)=push x(SourceBulkReading.prefix xs(SourceBulkReading.prefix ys rho))).
  rewrite ih;reflexivity.
Qed.
Lemma prefix_reverse:forall(xs:list V)rho,SourceBulkReading.prefix(rev xs)rho=HoleMonotonicity.consList xs rho.
Proof.
  induction xs;intros rho;cbn[rev HoleMonotonicity.consList];[reflexivity|].
  rewrite prefix_append;cbn[SourceBulkReading.prefix];apply IHxs.
Qed.
Lemma frame:forall(ps:list V)(major:V)(rho:nat->V),SourceProjectionReading.bodyFrame ps major rho=push major(HoleMonotonicity.consList ps rho).
Proof. intros;unfold SourceProjectionReading.bodyFrame;cbn[SourceBulkReading.prefix];rewrite prefix_reverse;reflexivity. Qed.
Theorem arguments:forall(cval:Name->(Name->nat)->V)env phi np ps major rho,length ps=np->
  map(interp cval env phi(SourceProjectionReading.bodyFrame ps major rho))(structProjPs np)=ps.
Proof.
  intros cval env phi np ps major rho hp;subst np;unfold structProjPs;rewrite map_map,frame.
  transitivity(map(fun i=>nth i ps pt)(seq 0(length ps)));[|apply FormerReplacementReading.map_seq_nth].
  apply map_ext_in;intros i hi;apply in_seq in hi;cbn[interp].
  replace(length ps-i)with(S(length ps-1-i))by lia;cbn[push].
  apply BlockParameterValues.consList_nth;lia.
Qed.
Theorem denoted:forall(cval:Name->(Name->nat)->V)env phi np rho,Forall(WellDenoted cval env phi rho)(structProjPs np).
Proof. intros;unfold structProjPs;apply Forall_map,Forall_forall;intros;exact I. Qed.
Theorem closed:forall np,Forall(fun e=>hasFvar e=false)(structProjPs np).
Proof. intro;unfold structProjPs;apply Forall_map,Forall_forall;intros;reflexivity. Qed.
End Frame.
End SourceTableParameterFrame.
Print Assumptions SourceTableParameterFrame.arguments.
