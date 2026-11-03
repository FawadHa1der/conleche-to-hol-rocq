(** Complete result correspondence for exact compileRegArgs. A failing
    argument reaches ca_error; bounds-analysis assumptions remain explicit. *)
From Stdlib Require Import Lists.List Strings.String micromega.Lia.
From ConLeche Require Import X64 X64Hoare X64Ownership X64ExitHoare AguaL AguaLGenErrorContract
  AguaLCompileContext AguaLCompileValues AguaLValueRefinement AguaLArgsErrors
  AguaLRegisterArgsContract AguaLRegisterArgsCorrect.
Import ListNotations X64 X64Hoare X64Ownership X64ExitHoare AguaLGenErrorContract
  AguaLCompileContext AguaLCompileValues AguaLValueRefinement AguaLArgsErrors
  AguaLRegisterArgsContract AguaLRegisterArgsCorrect.
Set Implicit Arguments.
Module AguaLRegisterArgsErrors.
Theorem compileRegArgs_error c w l es : forall fr rs budget d err,
  AguaL.evalArgs es l=AguaL.Error err -> RegArgsPre c w l d fr rs es budget -> Analysis (genContext c) l ->
  Exits (compileRegArgs c fr rs es) "ca_error"%string (fun t=>t=d).
Proof.
  induction es as [|e es IH]; intros fr rs budget d err Error P Analysis; cbn [AguaL.evalArgs] in Error; [discriminate|].
  destruct rs as [|r rs]; [pose proof (rargs_length P); cbn [List.length] in H; lia|].
  destruct (AguaL.evalE e l) as [v|ee] eqn:E; cbn [AguaL.bind] in Error; cbn [compileRegArgs].
  - destruct (AguaL.evalArgs es l) as [vs|ee] eqn:Es; [discriminate|]. inversion Error; subst ee.
    eapply exits_prefix; [eapply triple_keeps with (P:=fun t=>t=d);
      [reflexivity|eapply valInto_correct; [exact E|exact (rargs_head_pre P)]]|].
    intros ds [V K]; eapply IH; [reflexivity|eapply rargs_tail_pre; [exact P|exact V|exact K]|exact Analysis].
  - inversion Error; subst ee; eapply exits_suffix; eapply valInto_error; [exact E|exact (rargs_head_pre P)|exact Analysis].
Qed.
Theorem compileRegArgs_refines c w l d fr rs es budget : RegArgsPre c w l d fr rs es budget -> Analysis (genContext c) l ->
  match AguaL.evalArgs es l with
  | AguaL.Ok vs=>Triple (compileRegArgs c fr rs es) (fun t=>t=d) (fun t=>RegArgsResult c d fr rs es vs t)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileRegArgs c fr rs es) "ca_error"%string (fun t=>t=d)
  end.
Proof.
  intros P Analysis; destruct (AguaL.evalArgs es l) as [vs|err] eqn:E.
  - eapply compileRegArgs_correct; [exact E|exact P].
  - split; [eapply evalArgs_error_is_bounds; exact E|eapply compileRegArgs_error; [exact E|exact P|exact Analysis]].
Qed.
Print Assumptions compileRegArgs_refines.
End AguaLRegisterArgsErrors.
