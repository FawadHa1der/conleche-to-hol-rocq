(** Successful full source inference checks every interpreted literal in
    its input, including literals beneath empty dependent domains. This is
    a syntactic execution theorem, independent of semantic inhabitation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreLiterals CoreReduction CoreInference CoreKnot OpenTyping FlatNameSupport.
Import ListNotations.
Unset Implicit Arguments.
Module SourceLiteralInputs.
Import BlockInstallation CoreReduction.
Fixpoint scan natOk strOk e:=match e with
  |ELit(LitNat _)=>natOk|ELit(LitStr _)=>strOk
  |EApp a b|ELam a b|EForall a b=>scan natOk strOk a&&scan natOk strOk b
  |ELet _ v b=>scan natOk strOk v&&scan natOk strOk b
  |EProj _ _ e=>scan natOk strOk e|_=>true end.
Definition guarded env:=scan(CoreLiterals.natLitSupported env)(CoreLiterals.strLitSupported env).
Lemma instantiate_back:forall e n s v k,scan n s(instantiate1 e v k)=true->scan n s e=true.
Proof.
  induction e;intros nOk sOk v k he;cbn[instantiate1 scan]in *;try reflexivity;try exact he.
  all:try(apply andb_true_iff in he as[ha hb];apply andb_true_iff;split;[eapply IHe1;exact ha|eapply IHe2;exact hb]).
  - apply andb_true_iff in he as[ha hb];apply andb_true_iff;split;[eapply IHe2;exact ha|eapply IHe3;exact hb].
  - eapply IHe;exact he.
Qed.
Lemma instantiate:forall e n s v k,scan n s e=true->scan n s v=true->scan n s(instantiate1 e v k)=true.
Proof.
  induction e;intros nOk sOk v k he hv;cbn[instantiate1 scan]in *;try reflexivity;try exact he.
  all:try solve[destruct(n=?k);[exact hv|destruct(k<?n);reflexivity]].
  all:try(apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity).
  - apply andb_true_iff in he as[ha hb];rewrite IHe2,IHe3 by assumption;reflexivity.
  - apply IHe;assumption.
Qed.
Lemma close:forall e n s d k,scan n s(closeN d k e)=scan n s e.
Proof.
  induction e;intros;cbn[closeN scan];try reflexivity;try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe2,IHe3;reflexivity.
Qed.
Lemma app_args:forall e n s,scan n s e=true->forallb(scan n s)(getAppArgs e)=true.
Proof.
  induction e;intros nOk sOk he;cbn[getAppArgs];try reflexivity.
  cbn[scan]in he;apply andb_true_iff in he as[hf ha];rewrite forallb_app;cbn[forallb];rewrite(IHe1 _ _ hf),ha;reflexivity.
Qed.
Theorem body:forall env r,
  (forall d e T,infer r env d e=ret T->guarded env e=true)->
  forall d e T,CoreInference.body true r env d e=ret T->guarded env e=true.
Proof.
  intros env r lower d e T hr;destruct e;cbn[CoreInference.body]in hr;try discriminate;try reflexivity.
  - apply bind_ok in hr as[tf[hf hr]];apply bind_ok in hr as[wt[hw hr]];destruct wt;try discriminate.
    apply bind_ok in hr as[[][hcheck hr]];apply bind_ok in hcheck as[ta[ha hcheck]].
    unfold guarded;cbn[scan];apply andb_true_iff;split;[exact(lower _ _ _ hf)|exact(lower _ _ _ ha)].
  - apply bind_ok in hr as[[][hdom hr]];apply bind_ok in hdom as[ty[ht hdom]];
      apply bind_ok in hr as[bt[hb hr]].
    unfold guarded;cbn[scan];apply andb_true_iff;split;[exact(lower _ _ _ ht)|].
    exact(instantiate_back e2 _ _ _ _ (lower _ _ _ hb)).
  - apply bind_ok in hr as[ty[ht hr]];apply bind_ok in hr as[u[hu hr]];apply bind_ok in hr as[bt[hb hr]].
    unfold guarded;cbn[scan];apply andb_true_iff;split;[exact(lower _ _ _ ht)|].
    exact(instantiate_back e2 _ _ _ _ (lower _ _ _ hb)).
  - apply bind_ok in hr as[[][hcheck hr]];apply bind_ok in hcheck as[ty[ht hcheck]];
      apply bind_ok in hcheck as[u[hu hcheck]];apply bind_ok in hcheck as[tv[hv hcheck]].
    unfold guarded;cbn[scan];apply andb_true_iff;split;[exact(lower _ _ _ hv)|].
    exact(instantiate_back e3 _ _ _ _ (lower _ _ _ hr)).
  - destruct l;unfold guarded;cbn[scan];destruct(CoreLiterals.natLitSupported env)eqn:hn;try discriminate;try reflexivity;
      destruct(CoreLiterals.strLitSupported env)eqn:hs;try discriminate;reflexivity.
  - apply bind_ok in hr as[ty[ht hr]];exact(lower _ _ _ ht).
Qed.
Theorem full:forall fuel mode env d e T,infer(CoreKnot.pureKnot mode fuel)env d e=ret T->guarded env e=true.
Proof.
  induction fuel;intros mode env d e T hr;[discriminate|].
  change(CoreInference.body true(CoreKnot.pureKnot mode fuel)env d e=ret T)in hr.
  eapply body;[intros;eapply(IHfuel mode env);eassumption|exact hr].
Qed.
Theorem old_literals:forall e env0 env1,
  (CoreLiterals.natLitSupported env1=true->constsResolve env0(ELit(LitNat 0))=true)->
  (CoreLiterals.strLitSupported env1=true->constsResolve env0(ELit(LitStr []))=true)->
  guarded env1 e=true->FlatNameSupport.literals env0 e=true.
Proof.
  induction e;intros env0 env1 hn hs he;cbn[FlatNameSupport.literals];try reflexivity.
  all:try(unfold guarded in he;cbn[scan]in he;apply andb_true_iff in he as[ha hb];apply andb_true_iff;split;[eapply IHe1;eassumption|eapply IHe2;eassumption]).
  - unfold guarded in he;cbn[scan]in he;apply andb_true_iff in he as[ha hb];apply andb_true_iff;split;[eapply IHe2;eassumption|eapply IHe3;eassumption].
  - destruct l;[apply hn|apply hs];exact he.
  - apply IHe with(env1:=env1);assumption.
Qed.
End SourceLiteralInputs.
Print Assumptions SourceLiteralInputs.full.
