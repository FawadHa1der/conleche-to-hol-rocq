(** CLI reporting keeps the original parse count and the exact selected
    mode, with an erasure to the already checked CLI configuration path. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax Frontend ExportFastDriver SourceCliArgs SourceCliRun SourceDriverReport SourceAcceptedOutput.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCliReport.
Module A:=SourceCliArgs.
Module R:=SourceDriverReport.
Inductive Outcome:=HelpShown|UsageError|ArgumentError(message:A.Text)
 |Checked(file:A.Text)(mode:CheckMode)(stride jobs:nat)(skipMark:bool)(report:R.Report).
Definition erase out:=match out with
 |HelpShown=>SourceCliRun.HelpShown|UsageError=>SourceCliRun.UsageError|ArgumentError message=>SourceCliRun.ArgumentError message
 |Checked file mode stride jobs mark report=>SourceCliRun.Checked file mode stride jobs mark(R.erase report)end.
Definition run argv hardware pins inputs missing hash:option Outcome:=match A.dispatch argv hardware with
 |A.Help=>Some HelpShown|A.Usage=>Some UsageError|A.Bad message=>Some(ArgumentError message)
 |A.Check file mode stride jobs mark=>option_map(Checked file mode stride jobs mark)
   (R.run mode pins(inputs file)missing hash jobs)end.
Theorem erasure argv hardware pins inputs missing hash:
 option_map erase(run argv hardware pins inputs missing hash)=SourceCliRun.run argv hardware pins inputs missing hash.
Proof.
 unfold run,SourceCliRun.run;destruct(A.dispatch argv hardware)as[|message| |file mode stride jobs mark];try reflexivity.
 rewrite <-R.erasure;destruct(R.run mode pins(inputs file)missing hash jobs);reflexivity.
Qed.
Theorem selected argv hardware pins inputs missing hash file mode stride jobs mark report:
 run argv hardware pins inputs missing hash=Some(Checked file mode stride jobs mark report)->
 R.run mode pins(inputs file)missing hash jobs=Some report.
Proof.
 unfold run;destruct(A.dispatch argv hardware)as[|message| |f m progress workers skip];try discriminate.
 destruct(R.run m pins(inputs f)missing hash workers)as[r|]eqn:Run;[|discriminate].
 intro Equal;inversion Equal;subst;exact Run.
Qed.
Theorem accepted argv hardware pins inputs missing hash file mode stride jobs mark n out:
 run argv hardware pins inputs missing hash=Some(Checked file mode stride jobs mark(R.Checked n(inr out)))->
 SourceCliRun.run argv hardware pins inputs missing hash=Some(SourceCliRun.Checked file mode stride jobs mark(inr out)).
Proof. intro Run;rewrite <-(erasure argv hardware pins inputs missing hash),Run;reflexivity. Qed.
Theorem count argv hardware pins inputs missing hash file mode stride jobs mark n out:
 run argv hardware pins inputs missing hash=Some(Checked file mode stride jobs mark(R.Checked n(inr out)))->
 exists st,ExportFastDriver.parseChunks(inputs file)=inr st /\ n=List.length(st_decls st).
Proof. intro Run;apply(R.count mode pins(inputs file)missing hash jobs n(inr out));eapply selected;exact Run. Qed.
Definition acceptedStdout out:=match out with
 |Checked _ mode _ _ _(R.Checked n(inr _))=>Some(SourceAcceptedOutput.line mode n)|_=>None end.
Theorem stdout_count argv hardware pins inputs missing hash file mode stride jobs mark n out:
 run argv hardware pins inputs missing hash=Some(Checked file mode stride jobs mark(R.Checked n(inr out)))->
 exists st,ExportFastDriver.parseChunks(inputs file)=inr st /\
 acceptedStdout(Checked file mode stride jobs mark(R.Checked n(inr out)))=Some(SourceAcceptedOutput.line mode(List.length(st_decls st))).
Proof. intro Run;destruct(count argv hardware pins inputs missing hash file mode stride jobs mark n out Run)as[st[Parsed Count]];exists st;split;[exact Parsed|subst n;reflexivity]. Qed.
End SourceCliReport.
Print Assumptions SourceCliReport.accepted.
Print Assumptions SourceCliReport.stdout_count.
