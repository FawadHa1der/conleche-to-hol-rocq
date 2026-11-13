(** Model extension preserves an already satisfied annotation context.
    Each annotation is transported with its own well-denotation witness. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SourceModelExtension.
Unset Implicit Arguments.
Module SourceModelContext.
Section Extension.
Context{V:Type}{ST:SetTheory V}.
Variables(env next:Env)(cval nextval:Name->(Name->nat)->V).
Hypothesis growth:SourceModelExtension.Holds env cval next nextval.
Theorem satisfied:forall gamma phi rho,Sat cval env phi gamma rho->Sat nextval next phi gamma rho.
Proof.
  induction gamma;intros phi rho sat;[exact I|].
  destruct sat as[tail[denoted[type member]]].
  destruct(SourceModelExtension.denotation env cval next nextval growth a phi(shiftE 1 0 rho)denoted)as[equal ready].
  cbn[Sat];split;[apply IHgamma;exact tail|split;[exact ready|rewrite equal;exact(conj type member)]].
Qed.
End Extension.
End SourceModelContext.
Print Assumptions SourceModelContext.satisfied.
