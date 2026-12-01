(** Zero fuel has no lookup effects and retains each source entry's
    exact diagnostic. This is the base of the effectful recursive knot. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import Syntax SourceDiagnosticFuel SourcePromiseState SourcePromiseCore.
Unset Implicit Arguments.
Module SourcePromiseFuel.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Definition exhausted{A}(message:string):S.CheckCM A:=S.pure(SourceDiagnosticFuel.exhausted message).
Definition zero:=C.mkCoreFns
 (fun _ _ _=>exhausted("fuel exhausted: whnfCore"%string))
 (fun _ _=>exhausted("fuel exhausted: whnf"%string))
 (fun _ _=>exhausted("fuel exhausted: infer"%string))
 (fun _ _ _=>exhausted("fuel exhausted: defeq"%string))
 (fun _ _ _=>exhausted("fuel exhausted: defeq"%string))
 (fun _ _=>exhausted("fuel exhausted: infer"%string)).
Theorem related fe:C.Related fe zero SourceDiagnosticFuel.zero.
Proof. constructor;intros;intro cache;reflexivity. Qed.
End SourcePromiseFuel.
Print Assumptions SourcePromiseFuel.related.
