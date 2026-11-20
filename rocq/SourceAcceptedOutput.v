(** Exact accepted stdout line, including the mode and the parsed file
    record count. IO.println contributes its terminating newline. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax ScanTypes ScanDecimalRender.
Import ListNotations.
Open Scope list_scope.
Unset Implicit Arguments.
Module SourceAcceptedOutput.
Definition modeTag mode:=match mode with ModeVerified|ModeVerifiedEager=>ScanTypes.bytes("--verified"%string)
 |ModeTrusted|ModeTrustedEager=>ScanTypes.bytes("--trusted"%string)end.
Definition line mode records:=ScanTypes.bytes("con-leche: accepted "%string)++ScanDecimalRender.digits records++
 ScanTypes.bytes(" declarations ("%string)++modeTag mode++ScanTypes.bytes(")"%string)++[10].
Theorem verified_tag mode:verifiedChecks mode=true->modeTag mode=ScanTypes.bytes("--verified"%string).
Proof. destruct mode;try discriminate;reflexivity. Qed.
Theorem trusted_tag mode:verifiedChecks mode=false->modeTag mode=ScanTypes.bytes("--trusted"%string).
Proof. destruct mode;try discriminate;reflexivity. Qed.
End SourceAcceptedOutput.
Print Assumptions SourceAcceptedOutput.verified_tag.
