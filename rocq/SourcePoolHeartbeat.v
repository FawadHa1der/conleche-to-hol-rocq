(** Source checkHeartbeat's progress lane: millisecond clock, live-report
    computation, one stderr write and flush, all inside the caller's mutex.
    The live-report program is an explicit composition parameter here. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import Syntax CachedPending SourceCheckerSplit SourceSerialHeartbeat SourceDriverText
 DisplayName ScanTypes ScanDecimalRender SourceProcessEffects SourceIOEffects SourceIOTraceFacts SourceIOControl.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourcePoolHeartbeat.
Module H:=SourceSerialHeartbeat.
Definition line completed total pc now t0 extra:=ScanTypes.bytes("con-leche: check "%string)++
 ScanDecimalRender.digits completed++ScanTypes.bytes("/"%string)++ScanDecimalRender.digits total++
 ScanTypes.bytes(" "%string)++H.kindWord(SourceCheckerSplit.kind(CachedPending.group pc))++ScanTypes.bytes(" "%string)++
 DisplayName.render(cv_name(SourceCheckerSplit.header(CachedPending.group pc)))++ScanTypes.bytes(" t="%string)++
 SourceDriverText.msSecs(now-t0)++ScanTypes.bytes("s"%string)++extra++[10].
Definition run(report:Program Text)stride completed total pc t0:=
 if H.due stride completed then bind(request MonoMs)(fun now=>
 bind report(fun extra=>H.writeFlush(line completed total pc now t0 extra)))else Return tt.
Theorem no_extra completed total pc now t0:
 line completed total pc now t0[]=H.checkLine completed total pc now t0.
Proof. reflexivity. Qed.
Theorem no_exit report stride completed total pc t0:NoExit report->NoExit(run report stride completed total pc t0).
Proof.
 intro NoExitReport;unfold run;destruct(H.due stride completed);[|constructor].
 apply no_exit_bind;[apply(no_exit_request NatKind)|intro now].
 apply no_exit_bind;[exact NoExitReport|intro extra;apply H.write_no_exit].
Qed.
Theorem disabled report completed total pc t0:run report 0 completed total pc t0=Return tt.
Proof. reflexivity. Qed.
End SourcePoolHeartbeat.
Print Assumptions SourcePoolHeartbeat.no_exit.
