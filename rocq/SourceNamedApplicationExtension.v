(** A particular named application keeps its value across model growth
    when its actual arguments are well denoted. This is a local reading
    theorem, not a transfer of a checker service to new contexts. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics OpenTyping OpenSyntaxFacts SpineModel SourceSpines SourceModelExtension.
Unset Implicit Arguments.
Module SourceNamedApplicationExtension.
Section Extension.
Context{V:Type}{ST:SetTheory V}.
Variables(env next:Env)(cval nextval:Name->(Name->nat)->V).
Hypothesis growth:SourceModelExtension.Holds env cval next nextval.
Theorem reading:forall n ci us ds d phi rho,
  Env_find env n=Some ci->
  (forall a,In a ds->WellDenoted cval env phi rho(OpenTyping.readAt d a))->
  interp nextval next phi rho(OpenTyping.readAt d(mkAppN(EConst n us)ds))=
  interp cval env phi rho(OpenTyping.readAt d(mkAppN(EConst n us)ds)).
Proof.
  intros n ci us ds d phi rho found arguments.
  rewrite !SourceSpines.reading,!SpineModel.interp_apps.
  cbn[OpenTyping.readAt closeN interp].
  rewrite found,(SourceModelExtension.lookup _ _ _ _ growth n ci found),
    (SourceModelExtension.leaf _ _ _ _ growth n ci found).
  f_equal;rewrite !map_map;apply map_ext_in;intros a inside.
  exact(proj1(SourceModelExtension.denotation env cval next nextval growth _ phi rho(arguments a inside))).
Qed.
End Extension.
End SourceNamedApplicationExtension.
Print Assumptions SourceNamedApplicationExtension.reading.
