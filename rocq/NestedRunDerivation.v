(** Every successful fueled positivity walk has the full source derivation
    and exact constructor-record provenance, including nested cache hits.
    The recursive callback premise is discharged by induction on actual
    fuel. The remaining operation premise is raw whnf frame preservation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame SourceScopes ParameterContextBridge
  CachedIotaLists FlatPosDeriv FlatPosMono NestedPosDeriv NestedPosFacts NestedPosRecords
  NestedFieldDerivation NestedOccurrenceDerivation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedRunDerivation.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Extraction.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis root:RootOk ctx.
Lemma leaf:forall rec,NestedFieldDerivation.RunDeriv ops env ctx rec->
  forall prog dep kb e w st kind nf out,
  opWhnf ops env dep e=ret w->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))w=true->
  FlatPositivity.nestLeaf ops env ctx rec prog dep kb w st=ret(kind,(nf,out))->
  SourceFrame.Frame dep w->ProgScoped ctx prog->NestedPosRecords.Cache ops env ctx st->
  NestedPosRecords.Cache ops env ctx out /\exists trees,
    PosD ops env ctx(field prog dep kb e kind nf)trees /\NestedPosRecords.NodesIn ops env ctx st out trees.
Proof.
  intros rec derived prog dep kb e w st kind nf out normalized occurs run framed scoped cached.
  unfold FlatPositivity.nestLeaf in run;destruct(getAppFn w)eqn:head;try discriminate.
  - apply bind_ok in run as[hole[found run]];apply unwrap_ok in found.
    apply bind_ok in run as[[][guarded run]];apply guard_ok in guarded as[guarded _].
    apply andb_true_iff in guarded as[indices arity];apply Nat.eqb_eq in arity.
    assert(no_indices:forall x,In x(getAppArgs w)->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))x=false)
      by(intros x hx;apply negb_true_iff;exact(proj1(forallb_forall _ _)indices x hx)).
    pose proof(FlatPositivityMono.nestHoleAt_bounds ctx prog n hole found)as[lo hi].
    destruct(n<?hiAt ctx 0)eqn:which;inversion run;subst kind nf out;split;[exact cached| |exact cached|];exists[];split.
    + apply Nat.ltb_lt in which;pose proof(NestedPosFacts.root ctx prog n hole found which)as equal;subst hole.
      destruct root as[params[canonical root_arity]].
      eapply pos_hole;[exact normalized|exact occurs|exact head|exact lo|exact which| |exact no_indices].
      cbn[holeKey keyName keyArgs]in arity;rewrite params in arity.
      rewrite root_arity in arity by(unfold hiAt in which;lia);lia.
    + apply NestedPosRecords.nodes_nil;reflexivity.
    + apply Nat.ltb_ge in which.
      eapply pos_frame_hole;[exact normalized|exact occurs|exact head|exact which|exact hi|
        exact(NestedPosFacts.frame ctx prog n hole found which)|exact no_indices|exact arity].
    + apply NestedPosRecords.nodes_nil;reflexivity.
  - apply bind_ok in run as[[][outside run]];apply guard_ok in outside as[outside _];apply negb_true_iff in outside.
    apply bind_ok in run as[[k final][container run]];inversion run;subst kind nf out.
    exact(NestedOccurrenceDerivation.occurrence ops env ctx rec scopes lookup derived prog dep kb e w n l st k final
      normalized occurs head outside container(CachedIotaLists.args_frame dep w framed)scoped cached).
Qed.
Hypothesis normal:forall d e w,opWhnf ops env d e=ret w->SourceFrame.Frame d e->SourceFrame.Frame d w.
Theorem run:forall fuel,NestedFieldDerivation.RunDeriv ops env ctx(nestPos ops env ctx fuel).
Proof.
  induction fuel as[|fuel ih];intros prog dep kb e st kind nf out executed lower framed scoped cached;[discriminate|].
  cbn[nestPos]in executed;apply bind_ok in executed as[w[normalized executed]].
  pose proof(normal dep e w normalized framed)as normal_frame.
  destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))w)eqn:occurs;cbn[negb]in executed.
  - destruct w.
    all: try match type of executed with context[getAppFn ?w]=>
      change(FlatPositivity.nestLeaf ops env ctx(nestPos ops env ctx fuel)prog dep kb w st=ret(kind,(nf,out)))in executed;
      exact(leaf(nestPos ops env ctx fuel)ih prog dep kb e w st kind nf out normalized occurs executed normal_frame scoped cached)end.
    apply bind_ok in executed as[[][ordinary executed]];apply guard_ok in ordinary as[ordinary _];apply negb_true_iff in ordinary.
    apply bind_ok in executed as[[k[body final]][recursive executed]];inversion executed;subst kind nf out.
    destruct(ParameterContextBridge.frame_pi_parts dep w1 w2 normal_frame)as[domain[body_scope[body_bound body_leaves]]].
    assert(opened:SourceFrame.Frame(S dep)(instantiate1 w2(EFVar dep w1)0))by(apply SourceFrame.frame_open;assumption).
    destruct(ih prog(S dep)(S kb)(instantiate1 w2(EFVar dep w1)0)st k body final recursive ltac:(lia)opened scoped cached)
      as[final_cache[trees[positive nodes]]].
    split;[exact final_cache|exists trees;split;[eapply pos_pi;[exact normalized|exact occurs|exact ordinary|exact positive]|exact nodes]].
  - inversion executed;subst kind nf out;split;[exact cached|exists[];split;[eapply pos_const;eassumption|]].
    apply NestedPosRecords.nodes_nil;reflexivity.
Qed.
End Extraction.
End NestedRunDerivation.
Print Assumptions NestedRunDerivation.run.
