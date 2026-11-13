(** Exact checker Name specialization of the defined finite name readback.
    String bytes and natural-number components are preserved without a
    decoding oracle. Physical pooled-string representation remains separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax AguaLArenaNameGraph AguaLArenaNameDenotation
  AguaLArenaNameDenotationProof AguaLArenaNameGraphExtension AguaLArenaNameEvaluationExtension.
Import AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameDenotationProof
  AguaLArenaNameGraphExtension AguaLArenaNameEvaluationExtension.
Unset Implicit Arguments.
Module AguaLArenaNameSyntax.
Fixpoint nameToSyntax (n:nameTree) : Syntax.Name := match n with
| NameAnon=>Syntax.NAnon | NameStr p s=>Syntax.NStr (nameToSyntax p) s | NameNum p k=>Syntax.NNum (nameToSyntax p) k end.
Fixpoint syntaxToName (n:Syntax.Name) : nameTree := match n with
| Syntax.NAnon=>NameAnon | Syntax.NStr p s=>NameStr (syntaxToName p) s | Syntax.NNum p k=>NameNum (syntaxToName p) k end.
Lemma name_syntax_roundtrip n : syntaxToName (nameToSyntax n)=n.
Proof. induction n; cbn [syntaxToName nameToSyntax]; congruence. Qed.
Lemma syntax_name_roundtrip n : nameToSyntax (syntaxToName n)=n.
Proof. induction n; cbn [syntaxToName nameToSyntax]; congruence. Qed.
Definition denoteSyntaxName graph fuel h := option_map nameToSyntax (denoteName graph fuel h).
Theorem syntax_name_sound graph fuel h n : denoteSyntaxName graph fuel h=Some n ->
  NameDenotes graph h (syntaxToName n).
Proof.
  unfold denoteSyntaxName; destruct (denoteName graph fuel h) as [a|] eqn:E; [|discriminate].
  intro H; inversion H; subst; rewrite name_syntax_roundtrip; eapply denote_name_sound; exact E.
Qed.
Theorem syntax_name_complete graph h n fuel : NameDenotes graph h (syntaxToName n) ->
  (nameDepth (syntaxToName n)<=fuel)%nat -> denoteSyntaxName graph fuel h=Some n.
Proof.
  intros D Bound; unfold denoteSyntaxName; rewrite (denote_name_complete graph h (syntaxToName n) D fuel Bound).
  cbn [option_map]; now rewrite syntax_name_roundtrip.
Qed.
Theorem syntax_name_extend before after fuel h n : NameViewsExtend before after ->
  denoteSyntaxName before fuel h=Some n -> denoteSyntaxName after fuel h=Some n.
Proof.
  intros Ext; unfold denoteSyntaxName; destruct (denoteName before fuel h) as [a|] eqn:E; [|discriminate].
  rewrite (denote_name_extend before after fuel h a Ext E); auto.
Qed.
Theorem syntax_name_mono graph fuel later h n : (fuel<=later)%nat ->
  denoteSyntaxName graph fuel h=Some n -> denoteSyntaxName graph later h=Some n.
Proof.
  intro Le; unfold denoteSyntaxName; destruct (denoteName graph fuel h) as [a|] eqn:E; [|discriminate].
  rewrite (denote_name_mono graph fuel later h a Le E); auto.
Qed.
Print Assumptions syntax_name_complete.
Print Assumptions syntax_name_extend.
End AguaLArenaNameSyntax.
