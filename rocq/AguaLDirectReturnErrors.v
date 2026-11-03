(** Every failing retRegs evaluation reaches ca_error using its actual
    optimized/fallback value paths and the preserved retSafe invariant. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Hoare X64Ownership X64ExitHoare AguaL AguaLGenErrorContract
  AguaLCompileContext AguaLCompileValues AguaLValueRefinement AguaLArgsErrors
  AguaLDirectReturnContract AguaLDirectReturnCorrect.
Import ListNotations X64 X64Hoare X64Ownership X64ExitHoare AguaLGenErrorContract
  AguaLCompileContext AguaLCompileValues AguaLValueRefinement AguaLArgsErrors
  AguaLDirectReturnContract AguaLDirectReturnCorrect.
Set Implicit Arguments.
Module AguaLDirectReturnErrors.
Theorem retRegs_error es : forall c w l d first fr i budget err,
  AguaL.evalArgs es l=AguaL.Error err -> DirectPre c w l d first es fr i budget -> Analysis (genContext c) l ->
  Exits (retRegs c fr i es) "ca_error"%string (fun t=>t=d).
Proof.
  induction es as [|e es IH]; intros c w l d first fr i budget err Error P Analysis; cbn [AguaL.evalArgs] in Error; [discriminate|].
  destruct (AguaL.evalE e l) as [v|ee] eqn:E; cbn [AguaL.bind] in Error; cbn [retRegs].
  - destruct (AguaL.evalArgs es l) as [vs|ee] eqn:Es; [discriminate|]. inversion Error; subst ee.
    eapply exits_prefix; [eapply triple_keeps with (P:=fun t=>t=d);
      [reflexivity|eapply valInto_correct; [exact E|exact (direct_head_pre P)]]|].
    intros ds [V K]; eapply IH; [exact Es|eapply direct_tail_pre; [exact P|exact V|exact K]|exact Analysis].
  - inversion Error; subst ee; apply exits_suffix; eapply valInto_error; [exact E|exact (direct_head_pre P)|exact Analysis].
Qed.
Theorem retRegs_refines c w l d first es fr i budget : DirectPre c w l d first es fr i budget -> Analysis (genContext c) l ->
  match AguaL.evalArgs es l with
  | AguaL.Ok vs=>Triple (retRegs c fr i es) (fun t=>t=d) (fun t=>DirectResult c w l d first es fr i budget vs t)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (retRegs c fr i es) "ca_error"%string (fun t=>t=d)
  end.
Proof.
  intros P Analysis; destruct (AguaL.evalArgs es l) as [vs|err] eqn:E.
  - eapply retRegs_correct; [exact E|exact P].
  - split; [eapply evalArgs_error_is_bounds; exact E|eapply retRegs_error; [exact E|exact P|exact Analysis]].
Qed.
Print Assumptions retRegs_refines.
End AguaLDirectReturnErrors.
