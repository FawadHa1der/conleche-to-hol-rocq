(** The actual round-zero branches preserve pending-record provenance. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportRoundBuilders ExportRoundsKeys ExportRoundsBuilder
 ExportRoundsZeroLookup ExportRoundsZero ExportRoundsZeroInvariant ExportRoundsPending.
Import ListNotations ScanTypes ExportRoundsZeroLookup ExportRoundsZero ExportRoundsPending.
Unset Implicit Arguments.
Module ExportRoundsPendingStep.
Theorem step_pending defaults P c0 recs p c s r:
 ExportRoundsZeroInvariant.TablesInv s(firstn p recs)->Invariant recs p s->nth_error recs p=Some r->
 bad(step defaults P c0 c p r s)=false->Invariant recs(S p)(step defaults P c0 c p r s).
Proof.
 intros[NI[LI EI]]Old Found.
 pose proof(proj1(ExportRoundsBuilder.key_rep Name(names s)_ NI))as NC.
 pose proof(proj1(ExportRoundsBuilder.key_rep Level(levels s)_ LI))as LC.
 pose proof(proj1(ExportRoundsBuilder.key_rep Expr(expressions s)_ EI))as EC.
 cbn[ExportRoundsBuilder.keys ExportRoundsKeys.count]in NC,LC,EC.
 unfold Invariant;destruct r;cbn[step].
 all: let preserve:=ltac:(eapply mono with(p:=p)(n:=names s)(l:=levels s)(e:=expressions s);
   [exact Old|lia|intros;eauto using old_slot|intros;eauto using old_slot|intros;eauto using old_slot])in
  try(intro;cbn[finish pend names levels expressions];preserve).
 - destruct(outOfOrder Name(names s)i);[discriminate|].
   destruct(ExportRoundBuilders.nameOf Miss(lk defaults P c0 c s)r)as[miss|value].
   + destruct miss;[|discriminate];intro;cbn[pend names levels expressions];apply append.
     * eapply mono with(p:=p)(n:=names s)(l:=levels s)(e:=expressions s);
        [exact Old|lia|intros;eauto using old_slot|auto|auto].
     * unfold RecordOK;cbn[pendingLine pos kn kl ke slot];split;[lia|split;[exact NC|split;[exact LC|split;[exact EC|]]]].
       rewrite Found;eapply new_slot;exact NI.
   + intro;cbn[pend names levels expressions];eapply mono with(p:=p)(n:=names s)(l:=levels s)(e:=expressions s);
      [exact Old|lia|intros;eauto using old_slot|auto|auto].
 - destruct(outOfOrder Level(levels s)i);[discriminate|].
   destruct(ExportRoundBuilders.levelOf Miss(lk defaults P c0 c s)r)as[miss|value].
   + destruct miss;[|discriminate];intro;cbn[pend names levels expressions];apply append.
     * eapply mono with(p:=p)(n:=names s)(l:=levels s)(e:=expressions s);
        [exact Old|lia|auto|intros;eauto using old_slot|auto].
     * unfold RecordOK;cbn[pendingLine pos kn kl ke slot];split;[lia|split;[exact NC|split;[exact LC|split;[exact EC|]]]].
       rewrite Found;eapply new_slot;exact LI.
   + intro;cbn[pend names levels expressions];eapply mono with(p:=p)(n:=names s)(l:=levels s)(e:=expressions s);
      [exact Old|lia|auto|intros;eauto using old_slot|auto].
 - destruct(outOfOrder Expr(expressions s)i);[discriminate|].
   destruct(ExportRoundBuilders.exprOf Miss Fail(lk defaults P c0 c s)r)as[miss|value].
   + destruct miss;[|discriminate];intro;cbn[pend names levels expressions];apply append.
     * eapply mono with(p:=p)(n:=names s)(l:=levels s)(e:=expressions s);
        [exact Old|lia|auto|auto|intros;eauto using old_slot].
     * unfold RecordOK;cbn[pendingLine pos kn kl ke slot];split;[lia|split;[exact NC|split;[exact LC|split;[exact EC|]]]].
       rewrite Found;eapply new_slot;exact EI.
   + intro;cbn[pend names levels expressions];eapply mono with(p:=p)(n:=names s)(l:=levels s)(e:=expressions s);
      [exact Old|lia|auto|auto|intros;eauto using old_slot].
Qed.
End ExportRoundsPendingStep.
Print Assumptions ExportRoundsPendingStep.step_pending.
