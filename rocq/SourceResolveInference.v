(** Both inference grades preserve raw constant resolution, using the
    installed type and projection bodies and the recursive syntactic
    contracts. No semantic typing-to-syntax implication is used. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreInference SourceResolveSyntax SourceResolveLiteral.
Unset Implicit Arguments.
Module SourceResolveInference.
Import BlockInstallation SourceResolveSyntax.
Section Inference.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis calls:Calls env r.
Hypothesis types:Types env.
Hypothesis projections:Projections env.
Lemma projection:forall sn i e te T,R env e->R env te->CoreInference.inferProjection env sn i e te=ret T->R env T.
Proof.
  intros sn i e te T he ht hr;unfold CoreInference.inferProjection in hr;destruct(getAppFn te);try discriminate.
  destruct(Env_findProj env n i)as[entry|]eqn:hentry;[|discriminate].
  destruct(Name_eqb n sn&&(length(getAppArgs te)=?pe_numParams entry)&&(length l=?length(pe_levelParams entry)));[|discriminate].
  apply bind_ok in hr as[u[hu hr]];inversion hr;subst T;unfold CoreInference.typeAt;apply bulk.
  - unfold R;rewrite levels;exact(projections n i entry hentry).
  - constructor;[exact he|apply Forall_rev,args;exact ht].
Qed.
Theorem body:forall full d e T,R env e->CoreInference.body full r env d e=ret T->R env T.
Proof.
  intros full d e T he hr;destruct e;cbn[CoreInference.body]in hr.
  - discriminate.
  - destruct(n<?d);[inversion hr;subst;exact he|discriminate].
  - inversion hr;subst;reflexivity.
  - destruct(Env_find env n)as[ci|]eqn:hf;[|discriminate].
    apply bind_ok in hr as[u[hu hr]];inversion hr;subst;unfold R;rewrite levels;exact(types n ci hf).
  - apply app in he as[hf ha];apply bind_ok in hr as[tf[htf hr]];apply bind_ok in hr as[w[hw hr]].
    pose proof(SourceResolveSyntax.full env r calls d e1 tf hf htf)as ht.
    pose proof(normal env r calls d tf w ht hw)as hfw;destruct w;try discriminate.
    change(constsResolve env w1&&constsResolve env w2=true)in hfw;apply andb_true_iff in hfw as[hA hB].
    apply bind_ok in hr as[u[hu hr]];inversion hr;subst;apply instantiate;assumption.
  - change(constsResolve env e1&&constsResolve env e2=true)in he;apply andb_true_iff in he as[hA hB].
    apply bind_ok in hr as[u[hu hr]];apply bind_ok in hr as[bt[hbt hr]];inversion hr;subst.
    change(constsResolve env e1&&constsResolve env(abstract1 bt d 0)=true);apply andb_true_iff;split;[exact hA|].
    apply abstract;eapply SourceResolveSyntax.full;[exact calls| |exact hbt];apply instantiate;[exact hB|exact hA].
  - repeat(apply bind_ok in hr as[?[_ hr]]);inversion hr;subst;reflexivity.
  - change(constsResolve env e1&&constsResolve env e2&&constsResolve env e3=true)in he;
      repeat rewrite andb_true_iff in he;destruct he as[[hA hv]hB].
    apply bind_ok in hr as[u[hu hr]];eapply SourceResolveSyntax.full;[exact calls| |exact hr];apply instantiate;[exact hB|exact hv].
  - destruct l;cbn[CoreInference.body]in hr.
    + destruct(CoreLiterals.CoreLiterals.natLitSupported env)eqn:hn;[inversion hr;subst;apply SourceResolveLiteral.nat_head;exact hn|discriminate].
    + destruct(CoreLiterals.CoreLiterals.strLitSupported env)eqn:hn;[inversion hr;subst;apply SourceResolveLiteral.string_head;exact hn|discriminate].
  - change(resolved env n&&constsResolve env e=true)in he;apply andb_true_iff in he as[hn he].
    apply bind_ok in hr as[te[hte hr]];apply bind_ok in hr as[te'[hte' hr]].
    eapply projection;[exact he| |exact hr];eapply normal;[exact calls|eapply SourceResolveSyntax.full;[exact calls|exact he|exact hte]|exact hte'].
Qed.
End Inference.
End SourceResolveInference.
Print Assumptions SourceResolveInference.body.
