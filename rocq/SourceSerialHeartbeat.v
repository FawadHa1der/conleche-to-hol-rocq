(** Exact serial install/check heartbeat lines and ordering.  Installation
    announces the next fold record; checking announces a successful record
    after its clocks, using completed count k+1 and no live-worker suffix. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax CachedPending SourceCheckerSplit SourceDriverText DisplayName ScanTypes ScanDecimalRender
 SourceProcessEffects SourceIOEffects SourceIOTraceFacts SourceIOControl.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourceSerialHeartbeat.
Module P:=SourceProcessEffects.
Definition text:=ScanTypes.bytes.
Definition digits:=ScanDecimalRender.digits.
Definition due stride count:=(0<?stride)&&(count mod stride=?0).
Definition writeFlush line:Program unit:=bind(request(UnitOp(P.WriteStderr line)))(fun _=>request(UnitOp P.FlushStderr)).
Definition installLine position total d now t0:=text("con-leche: install "%string)++digits position++text("/"%string)++digits total++
 text(" "%string)++SourceDriverText.label d++text(" t="%string)++SourceDriverText.msSecs(now-t0)++text("s"%string)++[10].
Definition install stride position total d t0:=if due stride position then
 bind(request MonoMs)(fun now=>writeFlush(installLine position total d now t0))else Return tt.
Definition kindWord kind:=text(match kind with SourceCheckerSplit.DefinitionValue=>"definition"%string
 |SourceCheckerSplit.TheoremValue=>"theorem"%string|SourceCheckerSplit.OpaqueValue=>"opaque"%string end).
Definition checkLine completed total pc now t0:=text("con-leche: check "%string)++digits completed++text("/"%string)++digits total++
 text(" "%string)++kindWord(SourceCheckerSplit.kind(CachedPending.group pc))++text(" "%string)++
 DisplayName.render(cv_name(SourceCheckerSplit.header(CachedPending.group pc)))++text(" t="%string)++
 SourceDriverText.msSecs(now-t0)++text("s"%string)++[10].
Definition check stride completed total pc t0:=if due stride completed then
 bind(request MonoMs)(fun now=>writeFlush(checkLine completed total pc now t0))else Return tt.
Lemma write_no_exit line:NoExit(writeFlush line).
Proof. apply no_exit_bind;[apply(no_exit_request UnitKind)|intro;apply(no_exit_request UnitKind)]. Qed.
Theorem install_no_exit stride position total d t0:NoExit(install stride position total d t0).
Proof. unfold install;destruct(due stride position);[apply no_exit_bind;[apply(no_exit_request NatKind)|intro;apply write_no_exit]|constructor]. Qed.
Theorem check_no_exit stride completed total pc t0:NoExit(check stride completed total pc t0).
Proof. unfold check;destruct(due stride completed);[apply no_exit_bind;[apply(no_exit_request NatKind)|intro;apply write_no_exit]|constructor]. Qed.
Theorem disabled position total d completed pc t0:
 install 0 position total d t0=Return tt /\ check 0 completed total pc t0=Return tt.
Proof. split;reflexivity. Qed.
End SourceSerialHeartbeat.
Print Assumptions SourceSerialHeartbeat.install_no_exit.
Print Assumptions SourceSerialHeartbeat.check_no_exit.
