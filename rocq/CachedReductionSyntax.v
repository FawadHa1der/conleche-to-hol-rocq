(** Actual cached beta peel and allocation-free iota arity precheck.
    The peel preserves complete CSOK through its real bulk-cache update.
    The precheck's negative branch is proved to be an actual iota miss. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceIndex ListInstantiation BulkFold IotaExecution
  MajorPreparation CoreReduction SourceFrame SourceReduction SourceSpines SpinalReduction
  CachedState CachedInvariant CachedBulk CachedSyntaxEffects CachedPrimitiveSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module CachedReductionSyntax.
Import BlockInstallation ListInstantiation SourceFrame CachedState CachedInvariant SpinalReduction.
Fixpoint betaPeelI t acc args{struct args}:CheckCM Step:=match args with
  |[]=>bindC(CachedBulk.instListM t acc 0)(fun e=>retC(Continue e))
  |a::rest=>match t with
    |ELam _ body=>betaPeelI body(a::acc)rest
    |_=>bindC(CachedBulk.instListM t acc 0)(fun e=>
      bindC(CachedPrimitiveSyntax.mkAppNM e(a::rest))(fun result=>retC(Continue result)))end end.
Theorem peel_effect:forall args mode env s t acc v out,CSOK mode env s ->
  betaPeelI t acc args s=ret(v,out) ->CSOK mode env out /\v=Continue(peelTerm t acc args).
Proof.
  induction args as[|a args ih];intros mode env s t acc v out hs hr.
  - cbn[betaPeelI]in hr;unfold bindC in hr;apply bind_ok in hr as[[e post][hb hr]];cbn[fst snd]in hr.
    inversion hr;subst post v;destruct(CachedSyntaxEffects.bulk mode env s t acc 0 e out hs hb)as[ho ->];auto.
  - destruct t;try(exact(ih mode env s t2(a::acc)v out hs hr)).
    all:cbn[betaPeelI]in hr;unfold bindC in hr;apply bind_ok in hr as[[e post][hb hr]];cbn[fst snd]in hr.
    all:inversion hr;subst post v;destruct(CachedSyntaxEffects.bulk mode env s _ acc 0 e out hs hb)as[ho ->];split;[exact ho|reflexivity].
Qed.
Theorem peel_frame:forall args d t acc,Frame d(instantiateList t acc 0) ->Forall(Frame d)args ->
  Frame d(peelTerm t acc args).
Proof.
  induction args as[|a args ih];intros d t acc ht ha;[exact ht|].
  inversion ha as[|? ? hfa hrest];subst.
  destruct t;try(apply(proj2(SourceSpines.frame(a::args)d _));split;[exact ht|exact ha]).
  cbn[peelTerm];apply ih;[|exact hrest];rewrite instantiateList_lam in ht.
  apply SourceReduction.frame_lam in ht as[hd[hw[hb hl]]];rewrite BulkFold.cons;apply frame_instantiate;assumption.
Qed.
Fixpoint iotaNumArgs e n:=match e with EApp f _=>iotaNumArgs f(S n)|_=>n end.
Theorem arg_count:forall e n,iotaNumArgs e n=n+length(getAppArgs e).
Proof.
  induction e;intros cursor;cbn[iotaNumArgs getAppArgs length];try lia.
  rewrite IHe1,length_app;cbn[length];lia.
Qed.
Definition iotaArityOk fe e:=match getAppFn e with
  |EConst c us=>match SourceIndex.find fe c with
    |Some(CIRec cv mI _ _)=>Nat.eqb(iotaNumArgs e 0)(mI+1)&&Nat.eqb(length us)(length(cv_lparams cv))
    |_=>false end|_=>false end.
Theorem arity_miss:forall fe env,(forall n,SourceIndex.find fe n=Env_find env n) ->
  forall mode calls d e,iotaArityOk fe e=false ->
  MajorPreparation.runIota mode calls env d e=ret None.
Proof.
  intros fe env lookup mode calls d e h;unfold iotaArityOk in h.
  unfold MajorPreparation.runIota,IotaExecution.iotaRec;destruct(getAppFn e);try reflexivity.
  rewrite lookup in h;destruct(Env_find env n)as[ci|];[destruct ci|];try reflexivity.
  rewrite arg_count in h;cbn[Nat.add]in h;rewrite h;reflexivity.
Qed.
End CachedReductionSyntax.
Print Assumptions CachedReductionSyntax.peel_effect.
Print Assumptions CachedReductionSyntax.peel_frame.
Print Assumptions CachedReductionSyntax.arity_miss.
