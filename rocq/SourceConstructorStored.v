(** Raw stored-syntax support survives the actual constructor batch.
    New constructor signatures are supplied by their executed checks;
    resolution is transported by name presence throughout the batch. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall SourceResolveSyntax SourceResolveStored AcceptedNameContext AcceptedReadSupport.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructorStored.
Import BlockInstallation SourceResolveSyntax.
Module B:=InductiveBlocks.
Module RS:=SourceResolveStored.
Lemma group_names:forall cs np env,RS.Names env(B.consSumCtors np cs env).
Proof.
  induction cs as[|[cv nf]cs ih];intros np env n hn;[exact hn|].
  cbn[B.consSumCtors];apply ih;apply RS.cons_names;exact hn.
Qed.
Lemma group:forall cs np env0 env,RS.Names env0 env->RS.Stored env->
  Forall(fun ca:ConstantVal*nat=>R env0(cv_type(fst ca)))cs->RS.Stored(B.consSumCtors np cs env).
Proof.
  induction cs as[|[cv nf]cs ih];intros np env0 env names stored checked;[exact stored|].
  inversion checked;subst;cbn[B.consSumCtors];apply(ih np env0).
  - intros n hn;apply RS.cons_names;apply names;exact hn.
  - apply RS.cons;[exact stored|split;[exact(RS.expression env0 env names _ H1)|split;[intros v he;discriminate|exact I]]].
  - assumption.
Qed.
Theorem batch:forall css np env0 env,RS.Names env0 env->RS.Stored env->
  Forall(fun ca:ConstantVal*nat=>R env0(cv_type(fst ca)))(concat css)->RS.Stored(B.consBlockCtors np css env).
Proof.
  induction css as[|cs css ih];intros np env0 env names stored checked;[exact stored|].
  cbn[concat]in checked;apply Forall_app in checked as[hc ht];cbn[B.consBlockCtors];apply(ih np env0).
  - intros n hn;apply group_names;apply names;exact hn.
  - exact(group cs np env0 env names stored hc).
  - exact ht.
Qed.
Theorem checked:forall ops env p members css sorts np,
  checkBlockCtors ops env env p members=ret(css,sorts)->RS.Stored env->RS.Stored(B.consBlockCtors np css env).
Proof.
  intros ops env p members css sorts np hr hs;apply(batch css np env env);[intros n hn;exact hn|exact hs|].
  apply Forall_forall;intros[cv nf]hc;apply(AcceptedNameContext.checked ops env cv).
  exact(AcceptedReadSupport.block_checked ops env env p members css sorts hr cv nf hc).
Qed.
End SourceConstructorStored.
Print Assumptions SourceConstructorStored.checked.
