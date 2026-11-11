#!/usr/bin/env python3
"""Expose actual ca_start ACCEPT as successful original-source checker runs."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    text = '''(** Explicit acceptance meaning of the real complete driver.
    This identifies the original staged source runs, without assuming
    their correspondence to a higher-level logical checker. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL AguaLTable
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLAbiSequential AguaLCompilerOutcome AguaLTrampolineExit
  AguaLDriverSource AguaLDriverSuccess X64Artifact AguaCheckerTable AguaCheckerCompleteDriverExecution.
Import ListNotations X64Words X64 X64Parse X64Layout AguaLTable
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLAbiSequential AguaLCompilerOutcome AguaLTrampolineExit
  AguaLDriverSource AguaLDriverSuccess.
Unset Implicit Arguments.
Definition checkerAccept := W 71757147230292%Z.
Definition CheckerDriverSourceAccepts input pins := exists firstValues firstMemory,
  checkerDriverFirst input pins=AguaL.Ok (firstValues,firstMemory) /\\
  (hd (W 0) firstValues=checkerAccept \\/
    ((halfModulus<=U (hd (W 0) firstValues))%Z /\\ exists secondValues secondMemory,
      checkerDriverSecond (sub (hd (W 0) firstValues) (W halfModulus)) firstMemory=
        AguaL.Ok (secondValues,secondMemory) /\\ hd (W 0) secondValues=checkerAccept)).
Lemma checker_driver_result_accepts input pins values memory :
  checkerDriverResult input pins=AguaL.Ok (values,memory) -> hd (W 0) values=checkerAccept ->
  CheckerDriverSourceAccepts input pins.
Proof.
  unfold checkerDriverResult,DriverResult; destruct (checkerDriverFirst input pins) as [[firstValues firstMemory]|err] eqn:First.
  - destruct (Z.ltb (U (hd (W 0) firstValues)) halfModulus) eqn:Marked; intros Run Accept.
    + inversion Run; subst values memory; exists firstValues,firstMemory; split; [exact First|left; exact Accept].
    + exists firstValues,firstMemory; split; [exact First|right; split; [apply Z.ltb_ge,Marked|]].
      exists values,memory; split; assumption.
  - discriminate.
Qed.
Lemma checker_driver_acceptance_observation base ip pp sp input pins original target s :
  ReturnedAt (DriverLayout (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
    (seqLayout checkerTable base 240 241 242 132) (checkerDriverFirst input pins)) sp original target
    (checkerDriverResult input pins) s ->
  regs (machine s) RDX=W 0 -> regs (machine s) RAX=checkerAccept -> CheckerDriverSourceAccepts input pins.
Proof.
  intros [PC Return] Status Accept.
  assert (Count:(0<nres (layoutTable (DriverLayout
    (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
    (seqLayout checkerTable base 240 241 242 132) (checkerDriverFirst input pins))))%nat).
  { apply driver_layout_cases; exact checker_driver_result_count. }
  destruct (driver_successful_word _ _ _ Count (returned_outcome Return) Status) as [values [memory [Run [Value Heap]]]].
  eapply checker_driver_result_accepts; [exact Run|rewrite <-Value; exact Accept].
Qed.
Theorem checker_driver_source_acceptance (h:Host (code checkerFile)) base size ip pp sp input pins target original :
  AbiCall base size ip pp sp input pins target original ->
  Eventually (hostExecutable h)
    (fun s=>ReturnedAt (DriverLayout (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
      (seqLayout checkerTable base 240 241 242 132) (checkerDriverFirst input pins)) sp original target
      (checkerDriverResult input pins) s /\\
      (regs (machine s) RDX=W 0 -> regs (machine s) RAX=checkerAccept -> CheckerDriverSourceAccepts input pins))
    (State original (labels (hostExecutable h) "ca_start"%string)).
Proof.
  intro Call; eapply eventually_weaken; [|exact (checker_driver_execution h base size ip pp sp input pins target original Call)].
  intros s Return; split; [exact Return|eapply checker_driver_acceptance_observation; exact Return].
Qed.
'''
    (args.output / 'AguaCheckerDriverAcceptance.v').write_text(text)
    print('Generated actual driver ACCEPT to original source-run correspondence.')


if __name__ == '__main__':
    main()
