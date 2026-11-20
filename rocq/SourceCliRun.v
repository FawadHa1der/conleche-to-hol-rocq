(** CLI configuration is consumed by the concrete checking lanes. Inputs
    are the file's observed chunk stream; file acquisition, stdout/stderr,
    telemetry, exceptions and the native process wrapper are separate effects.
    Help is a distinct outcome and is never an input acceptance certificate. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax SourceCliArgs SourceCliArgsFacts SourceDriverFrontend SourceScheduledFrontend SourceFastFrontend.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCliRun.
Module A:=SourceCliArgs.
Inductive Outcome:=HelpShown|UsageError|ArgumentError(message:A.Text)
 |Checked(file:A.Text)(mode:CheckMode)(stride jobs:nat)(skipMark:bool)(result:SourceScheduledFrontend.Failure+Env).
Definition run argv hardware pins inputs missing hash:option Outcome:=match A.dispatch argv hardware with
 |A.Help=>Some HelpShown|A.Usage=>Some UsageError|A.Bad message=>Some(ArgumentError message)
 |A.Check file mode stride jobs mark=>option_map(Checked file mode stride jobs mark)
   (SourceDriverFrontend.run mode pins(inputs file)missing hash jobs)end.
Theorem selected argv hardware pins inputs missing hash file mode stride jobs mark result:
 run argv hardware pins inputs missing hash=Some(Checked file mode stride jobs mark result)->
 A.dispatch argv hardware=A.Check file mode stride jobs mark /\
 SourceDriverFrontend.run mode pins(inputs file)missing hash jobs=Some result.
Proof.
 unfold run;destruct(A.dispatch argv hardware)as[|message| |f m progress workers skip]eqn:Dispatch;try discriminate.
 destruct(SourceDriverFrontend.run m pins(inputs f)missing hash workers)as[r|]eqn:Run;[|discriminate].
 intro Equal;inversion Equal;subst;split;[reflexivity|exact Run].
Qed.
Theorem checked argv hardware pins inputs missing hash file mode stride jobs mark out:
 run argv hardware pins inputs missing hash=Some(Checked file mode stride jobs mark(inr out))->
 SourceFastFrontend.run mode pins(inputs file)=inr out.
Proof.
 intro Accepted;destruct(selected argv hardware pins inputs missing hash file mode stride jobs mark(inr out)Accepted)as[_ Run].
 exact(SourceDriverFrontend.chunks mode pins(inputs file)missing hash jobs out Run).
Qed.
Theorem help argv hardware pins inputs missing hash:In(A.lit("--help"%string))argv->
 run argv hardware pins inputs missing hash=Some HelpShown.
Proof. intro Inside;unfold run;rewrite(SourceCliArgsFacts.help argv hardware Inside);reflexivity. Qed.
End SourceCliRun.
Print Assumptions SourceCliRun.checked.
Print Assumptions SourceCliRun.help.
