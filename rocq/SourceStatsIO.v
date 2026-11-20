(** Exact printStats effect order: phase/pool lines, optional check pool,
    caught RSS file read, optional RSS line, stderr flush.  Output failures
    propagate as IO errors; malformed RSS text retains its runtime panic. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import SourceStats SourceStatsRss SourceDriverText SourceProcessEffects
 SourceIOEffects SourceIOTraceFacts SourceIOControl SourceIOPanic.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourceStatsIO.
Module P:=SourceProcessEffects.
Module S:=SourceStats.
Module R:=SourceStatsRss.
Definition rssPath:=S.text("/proc/self/status"%string).
Definition panicText:=S.text("Nat expected"%string).
Definition peakRss:Program(option Text):=Call(ReadText rssPath)(fun reply=>match R.fromRead reply with
 |R.Absent=>Return None|R.Present value=>Return(Some value)|R.Panic=>Panic panicText end).
Definition peakValue reply:=match R.fromRead reply with
 |R.Absent=>Some None|R.Present value=>Some(Some value)|R.Panic=>None end.
Definition emit line:Program unit:=request(UnitOp(P.WriteStderr(S.text("con-leche: stats: "%string)++line++[10]))).
Definition emitEvent line:=Response(UnitOp(P.WriteStderr(S.text("con-leche: stats: "%string)++line++[10])))(inr tt).
Fixpoint emitLines(lines:list Text):Program unit:=match lines with
 |[]=>Return tt|line::rest=>bind(emit line)(fun _=>emitLines rest)end.
Definition phases parseMs installMs checkMs:=S.text("phases: parse "%string)++SourceDriverText.msSecs parseMs++
 S.text("s, install "%string)++SourceDriverText.msSecs installMs++S.text("s, check "%string)++
 match checkMs with Some c=>SourceDriverText.msSecs c++S.text("s"%string)|None=>S.text("not reached"%string)end.
Definition lines parseMs installMs checkMs inst instLabel chk chkLabel:=
 [phases parseMs installMs checkMs;S.line inst;S.topLine inst(S.text("installs"%string))instLabel]++
 match chk with None=>[]|Some c=>[S.line c;S.topLine c(S.text("checks"%string))chkLabel]end.
Definition peakLine rss:=match rss with None=>[]|Some value=>[S.text("peak RSS "%string)++value]end.
Definition printStats parseMs installMs checkMs inst instLabel chk chkLabel:Program unit:=
 bind(emitLines(lines parseMs installMs checkMs inst instLabel chk chkLabel))(fun _=>
 bind peakRss(fun rss=>bind(emitLines(peakLine rss))(fun _=>request(UnitOp P.FlushStderr)))).
Theorem emit_ok line:Runs(emit line)[emitEvent line](Normal tt).
Proof. constructor;[exact I|constructor]. Qed.
Theorem emit_failure line error:Runs(emit line)
 [Response(UnitOp(P.WriteStderr(S.text("con-leche: stats: "%string)++line++[10])))(inl error)](Fault error).
Proof. constructor;[reflexivity|constructor]. Qed.
Theorem lines_ok xs:Runs(emitLines xs)(map emitEvent xs)(Normal tt).
Proof.
 induction xs;cbn[emitLines map];[constructor|].
 change(Runs(bind(emit a)(fun _=>emitLines xs))([emitEvent a]++map emitEvent xs)(Normal tt)).
 eapply bind_normal;[apply emit_ok|exact IHxs].
Qed.
Theorem peak_ok reply value:peakValue reply=Some value->
 Runs peakRss[Response(ReadText rssPath)reply](Normal value).
Proof.
 unfold peakValue;destruct(R.fromRead reply)eqn:Parsed;intro Equal;try discriminate;
 inversion Equal;subst;constructor;[destruct reply;constructor|rewrite Parsed;constructor|
 destruct reply;constructor|rewrite Parsed;constructor].
Qed.
Theorem peak_normal events value:Runs peakRss events(Normal value)->
 exists reply,events=[Response(ReadText rssPath)reply] /\ peakValue reply=Some value.
Proof.
 intro Run;destruct(call_inv _ _ _ _ _ _ Run)as[reply[rest[Events[Good Next]]]].
 destruct(R.fromRead reply)eqn:Parsed;inversion Next;subst;exists reply;split;[reflexivity|unfold peakValue;rewrite Parsed;reflexivity|reflexivity|unfold peakValue;rewrite Parsed;reflexivity].
Qed.
Theorem peak_panic input:R.parse input=R.Panic->
 SourceIOPanic.Aborts peakRss[Response(ReadText rssPath)(inr input)]panicText.
Proof. intro Bad;constructor;[exact I|cbn[R.fromRead];rewrite Bad;constructor]. Qed.
Theorem normal_print parseMs installMs checkMs inst instLabel chk chkLabel reply rss:
 peakValue reply=Some rss->
 Runs(printStats parseMs installMs checkMs inst instLabel chk chkLabel)
 (map emitEvent(lines parseMs installMs checkMs inst instLabel chk chkLabel)++
 [Response(ReadText rssPath)reply]++map emitEvent(peakLine rss)++[Response(UnitOp P.FlushStderr)(inr tt)])(Normal tt).
Proof.
 intro Peak;unfold printStats;eapply bind_normal;[apply lines_ok|].
 eapply bind_normal;[apply peak_ok;exact Peak|].
 eapply bind_normal;[apply lines_ok|constructor;[exact I|constructor]].
Qed.
Lemma no_exit_lines xs:NoExit(emitLines xs).
Proof.
 induction xs as[|a xs IH].
 - exact(ReturnNoExit tt).
 - change(NoExit(bind(emit a)(fun _=>emitLines xs))).
   apply no_exit_bind;[unfold emit;apply(no_exit_request UnitKind)|intro;exact IH].
Qed.
Lemma no_exit_peak:NoExit peakRss.
Proof. constructor;intro reply;destruct(R.fromRead reply);constructor. Qed.
Theorem no_exit_print parseMs installMs checkMs inst instLabel chk chkLabel:
 NoExit(printStats parseMs installMs checkMs inst instLabel chk chkLabel).
Proof.
 apply no_exit_bind;[apply no_exit_lines|intro;apply no_exit_bind;[apply no_exit_peak|]].
 intro rss;apply no_exit_bind;[apply no_exit_lines|intro;apply(no_exit_request UnitKind)].
Qed.
Theorem malformed_aborts parseMs installMs checkMs inst instLabel chk chkLabel input:
 R.parse input=R.Panic->
 SourceIOPanic.Aborts(printStats parseMs installMs checkMs inst instLabel chk chkLabel)
 (map emitEvent(lines parseMs installMs checkMs inst instLabel chk chkLabel)++[Response(ReadText rssPath)(inr input)])panicText.
Proof.
 intro Bad;unfold printStats;eapply SourceIOPanic.bind_later_abort;[apply lines_ok|].
 apply SourceIOPanic.bind_abort;apply peak_panic;exact Bad.
Qed.
End SourceStatsIO.
Print Assumptions SourceStatsIO.normal_print.
Print Assumptions SourceStatsIO.malformed_aborts.
