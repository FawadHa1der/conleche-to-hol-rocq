(** All actual fueled positivity branches preserve restored table scope.
    Recursive walk contracts are discharged by induction on actual fuel;
    only installed raw scopes and real normalizer frame preservation remain. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FlatPosDeriv FlatPosMono SourceFrame SourceScopes
  ParameterContextBridge CachedIotaLists SourceCallImages NestedTableFields NestedTableOccurrences.
Import ListNotations.
Unset Implicit Arguments.
Module NestedTableRun.
Import BlockInstallation BlockPositivity FlatPositivityMono NestedTableFields.
Section Runs.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis parameters:Forall(Scoped(ctxNumParams ctx))(ctxParams ctx).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceFrame.Frame d e->SourceFrame.Frame d nf.
Lemma leaf:forall rec,WalkScoped ctx rec->forall prog dep kb w st kind nf out,
  FlatPositivity.nestLeaf ops env ctx rec prog dep kb w st=ret(kind,(nf,out))->
  SourceFrame.Frame dep w->SourceCallImages.Progressive ctx prog->StateScoped ctx st->
  SourceFrame.Frame dep nf /\StateScoped ctx out.
Proof.
  intros rec callback prog dep kb w st kind nf out run framed progressive table.
  unfold FlatPositivity.nestLeaf in run;destruct(getAppFn w)eqn:head;try discriminate.
  - apply bind_ok in run as[hole[found run]];apply bind_ok in run as[[][guarded run]];
      inversion run;subst kind nf out;exact(conj framed table).
  - apply bind_ok in run as[[][outside run]];apply bind_ok in run as[[k final][container run]];
      inversion run;subst kind nf out;split;[exact framed|].
    exact(NestedTableOccurrences.checked ops env ctx rec scopes lookup callback parameters prog dep kb n l(getAppArgs w)st k final
      container(CachedIotaLists.args_frame dep w framed)progressive table).
Qed.
Theorem run:forall fuel,WalkScoped ctx(nestPos ops env ctx fuel).
Proof.
  induction fuel as[|fuel IH];intros prog dep kb e st kind nf out executed framed progressive table;[discriminate|].
  cbn[nestPos]in executed;apply bind_ok in executed as[w[normalized executed]].
  pose proof(normal dep e w normalized framed)as normalFrame.
  destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))w)eqn:occurs;cbn[negb]in executed.
  - destruct w.
    all: try match type of executed with context[getAppFn ?w]=>
      change(FlatPositivity.nestLeaf ops env ctx(nestPos ops env ctx fuel)prog dep kb w st=ret(kind,(nf,out)))in executed;
      exact(leaf(nestPos ops env ctx fuel)IH prog dep kb w st kind nf out executed normalFrame progressive table)end.
    apply bind_ok in executed as[[][ordinary executed]];
      apply bind_ok in executed as[[k[body final]][recursive executed]];inversion executed;subst kind nf out.
    destruct(ParameterContextBridge.frame_pi_parts dep w1 w2 normalFrame)as[domain[bodyScope[bodyBound bodyLeaves]]].
    assert(opened:SourceFrame.Frame(S dep)(instantiate1 w2(EFVar dep w1)0))by(apply SourceFrame.frame_open;assumption).
    destruct(IH prog(S dep)(S kb)_ st k body final recursive opened progressive table)as[bodyFrame finalTable].
    split;[apply SourceFrame.frame_inferred_pi;assumption|exact finalTable].
  - inversion executed;subst kind nf out;split;[destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e);assumption|exact table].
Qed.
End Runs.
End NestedTableRun.
Print Assumptions NestedTableRun.run.
