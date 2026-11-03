(** Source literal expansion preserves the annotated frame and the closed
    reading. Guard validation supplies the actual constructor signatures. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockPositivity OpenSyntaxFacts OpenTyping
  SourceFrame SourceClaims SourceConstants LiteralSound CoreLiterals.
Unset Implicit Arguments.
Module SourceLiteral.
Import BlockPositivity OpenSyntaxFacts OpenTyping SourceFrame.
Lemma nat_closed : forall n, hasFvar (natLitToConstructor n)=false /\ bvarBound (natLitToConstructor n)=0.
Proof. intros [|n]; split; reflexivity. Qed.
Lemma chars_closed : forall s, hasFvar (charListToConstructor s)=false /\ bvarBound (charListToConstructor s)=0.
Proof.
  induction s as [|c s [hc hb]]; cbn [charListToConstructor hasFvar bvarBound]; [auto|rewrite hc,hb; auto].
Qed.
Lemma str_closed : forall s, hasFvar (strLitToConstructor s)=false /\ bvarBound (strLitToConstructor s)=0.
Proof. intros s; destruct (chars_closed s) as [hc hb]; cbn [strLitToConstructor hasFvar bvarBound]; rewrite hc,hb; auto. Qed.
Section Expansion.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Lemma closed_red : forall d e e', hasFvar e=false -> hasFvar e'=false -> bvarBound e'=0 ->
  (forall gamma, RedSem m phi gamma e e') -> SourceClaims.Red env m phi d e e'.
Proof.
  intros d e e' hc hc' hb' h hf; split; [apply SourceConstants.closed_frame; assumption|split].
  - intros l hl; rewrite (SourceConstants.closed_leaves e' hc') in hl; contradiction.
  - intros gamma rho hctx hs hg hw hn; unfold readAt in *.
    rewrite !closeN_of_no_fvar in * by assumption; exact (h gamma rho hs hw hn).
Qed.
Theorem nat_expansion : forall d n, CoreLiterals.natLitSupported env=true ->
  SourceClaims.Red env m phi d (ELit (LitNat n)) (natLitToConstructor n).
Proof.
  intros d n h; destruct (nat_closed n) as [hc hb]; apply closed_red;
    [reflexivity|exact hc|exact hb|intro gamma; apply LiteralSound.nat_expansion_sound; exact h].
Qed.
Theorem str_expansion : forall d s, CoreLiterals.strLitSupported env=true ->
  SourceClaims.Red env m phi d (ELit (LitStr s)) (strLitToConstructor s).
Proof.
  intros d s h; destruct (str_closed s) as [hc hb]; apply closed_red;
    [reflexivity|exact hc|exact hb|intro gamma; apply LiteralSound.str_expansion_sound; exact h].
Qed.
End Expansion.
End SourceLiteral.
Print Assumptions SourceLiteral.str_expansion.
