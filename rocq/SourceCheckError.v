(** The source CheckError constructors and CLI exit codes. The port's
    Exhausted constructor records liftFueled's notImplemented outcome;
    the core's own recursion-limit errors use Internal instead. Display
    payloads are explicit here and are not reconstructed from errorSite. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import ScanTypes BlockInstall.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourceCheckError.
Inductive Error:=NotImplemented(message:list nat)|Invalid(message:list nat)|Internal(message:list nat).
Definition exitCode error:=match error with NotImplemented _=>2|Invalid _=>1|Internal _=>3 end.
Definition render error:=match error with
 |NotImplemented message=>ScanTypes.bytes("not implemented yet: "%string)++message
 |Invalid message=>ScanTypes.bytes("invalid: "%string)++message
 |Internal message=>ScanTypes.bytes("internal error: "%string)++message end.
Definition kindExit kind:=match kind with BlockInstallation.Invalid=>1
 |Unsupported|Exhausted=>2|BlockInstallation.Internal=>3 end.
Definition blockExit error:=kindExit(errorKind error).
Definition hasKind kind error:Prop:=match kind,error with
 |BlockInstallation.Invalid,Invalid _|Unsupported,NotImplemented _
 |Exhausted,NotImplemented _|BlockInstallation.Internal,Internal _=>True|_,_=>False end.
Theorem code_matches kind error:hasKind kind error->kindExit kind=exitCode error.
Proof. destruct kind,error;cbn[hasKind];try contradiction;reflexivity. Qed.
Definition fueledFailure what:=NotImplemented(ScanTypes.bytes("resource limit: fuel exhausted: "%string)++what).
Theorem fueled_declines site what:hasKind(errorKind(mkBlockError Exhausted site))(fueledFailure what) /\
 blockExit(mkBlockError Exhausted site)=2 /\ exitCode(fueledFailure what)=2.
Proof. repeat split. Qed.
Theorem core_limit_internal:blockExit(mkBlockError BlockInstallation.Internal CoreWhnfLoopFuel)=3.
Proof. reflexivity. Qed.
Theorem nonzero error:blockExit error<>0.
Proof. destruct error as[k s];destruct k;discriminate. Qed.
Theorem code_range error:blockExit error<4.
Proof. destruct error as[k s];destruct k;repeat constructor. Qed.
End SourceCheckError.
Print Assumptions SourceCheckError.code_matches.
Print Assumptions SourceCheckError.fueled_declines.
