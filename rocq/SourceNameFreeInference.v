(** Both inference grades preserve deep member-name absence, using the
    installed type and projection bodies and the recursive syntactic
    contracts. No semantic typing-to-syntax implication is used. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax MemberNameSyntax BlockInstall CoreReduction CoreInference SourceNameFreeSyntax SourceNameFreeLiteral.
Unset Implicit Arguments.
Module SourceNameFreeInference.
Import BlockInstallation SourceNameFreeSyntax.
Section Inference.
Variables(env:Env)(names:list Name)(r:CoreReduction.Calls).
Hypothesis calls:Calls env names r.
Hypothesis types:Types env names.
Hypothesis projections:Projections env names.
Hypothesis nat_names:SourceNameFreeLiteral.NatNames env names.
Hypothesis string_names:SourceNameFreeLiteral.StringNames env names.
Lemma projection:forall sn i e te T,R names e->R names te->CoreInference.inferProjection env sn i e te=ret T->R names T.
Proof.
  intros sn i e te T he ht hr;unfold CoreInference.inferProjection in hr;destruct(getAppFn te);try discriminate.
  destruct(Env_findProj env n i)as[entry|]eqn:hentry;[|discriminate].
  destruct(Name_eqb n sn&&(length(getAppArgs te)=?pe_numParams entry)&&(length l=?length(pe_levelParams entry)));[|discriminate].
  apply bind_ok in hr as[u[hu hr]];inversion hr;subst T;unfold CoreInference.typeAt;apply bulk.
  - unfold R;rewrite levels;exact(projections n i entry hentry).
  - constructor;[exact he|apply Forall_rev,args;exact ht].
Qed.
Theorem body:forall full d e T,R names e->CoreInference.body full r env d e=ret T->R names T.
Proof.
  intros full d e T he hr;destruct e;cbn[CoreInference.body]in hr.
  - discriminate.
  - destruct(n<?d);[inversion hr;subst;exact he|discriminate].
  - inversion hr;subst;reflexivity.
  - destruct(Env_find env n)as[ci|]eqn:hf;[|discriminate].
    apply bind_ok in hr as[u[hu hr]];inversion hr;subst;unfold R;rewrite levels;exact(types n ci hf he).
  - apply app in he as[hf ha];apply bind_ok in hr as[tf[htf hr]];apply bind_ok in hr as[w[hw hr]].
    pose proof(SourceNameFreeSyntax.full env names r calls d e1 tf hf htf)as ht.
    pose proof(normal env names r calls d tf w ht hw)as hfw;destruct w;try discriminate.
    change(MemberNameSyntax.occDeep names w1||MemberNameSyntax.occDeep names w2=false)in hfw;apply orb_false_iff in hfw as[hA hB].
    apply bind_ok in hr as[u[hu hr]];inversion hr;subst;apply instantiate;assumption.
  - change(MemberNameSyntax.occDeep names e1||MemberNameSyntax.occDeep names e2=false)in he;apply orb_false_iff in he as[hA hB].
    apply bind_ok in hr as[u[hu hr]];apply bind_ok in hr as[bt[hbt hr]];inversion hr;subst.
    change(MemberNameSyntax.occDeep names e1||MemberNameSyntax.occDeep names(abstract1 bt d 0)=false);apply orb_false_iff;split;[exact hA|].
    apply abstract;eapply SourceNameFreeSyntax.full;[exact calls| |exact hbt];apply instantiate;[exact hB|exact hA].
  - repeat(apply bind_ok in hr as[?[_ hr]]);inversion hr;subst;reflexivity.
  - change(MemberNameSyntax.occDeep names e1||MemberNameSyntax.occDeep names e2||MemberNameSyntax.occDeep names e3=false)in he;
      repeat rewrite orb_false_iff in he;destruct he as[[hA hv]hB].
    apply bind_ok in hr as[u[hu hr]];eapply SourceNameFreeSyntax.full;[exact calls| |exact hr];apply instantiate;[exact hB|exact hv].
  - destruct l;cbn[CoreInference.body]in hr.
    + destruct(CoreLiterals.CoreLiterals.natLitSupported env)eqn:hn;[inversion hr;subst;eapply SourceNameFreeLiteral.nat_head;[exact nat_names|exact hn]|discriminate].
    + destruct(CoreLiterals.CoreLiterals.strLitSupported env)eqn:hn;[inversion hr;subst;eapply SourceNameFreeLiteral.string_head;[exact string_names|exact hn]|discriminate].
  - change(R names e)in he.
    apply bind_ok in hr as[te[hte hr]];apply bind_ok in hr as[te'[hte' hr]].
    eapply projection;[exact he| |exact hr];eapply normal;[exact calls|eapply SourceNameFreeSyntax.full;[exact calls|exact he|exact hte]|exact hte'].
Qed.
End Inference.
End SourceNameFreeInference.
Print Assumptions SourceNameFreeInference.body.
