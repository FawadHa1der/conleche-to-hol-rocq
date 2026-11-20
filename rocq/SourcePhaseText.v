(** Literal phase-boundary messages and labels of Driver/Run.checkDeclsIO.
    All differences are saturating Nat subtraction, including clocks that
    have not been assumed monotone. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import Syntax CachedPending SourceCheckerSplit SourceDriverText DisplayName
 SourceStats SourceSerialHeartbeat.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePhaseText.
Definition text:=SourceStats.text.
Definition digits:=SourceStats.digits.
Definition secs:=SourceDriverText.msSecs.
Definition installLabel(ds:list Declaration)k:=match nth_error ds k with
 |Some d=>SourceDriverText.label d++text(" (#"%string)++digits k++text(")"%string)
 |None=>text("record "%string)++digits k end.
Definition checkLabel(pcs:list CachedPending.Pending)k:=match nth_error pcs k with
 |Some pc=>SourceSerialHeartbeat.kindWord(SourceCheckerSplit.kind(CachedPending.group pc))++text(" "%string)++
  DisplayName.render(cv_name(SourceCheckerSplit.header(CachedPending.group pc)))++
  text(" (#"%string)++digits(CachedPending.position pc)++text(")"%string)
 |None=>text("check "%string)++digits k end.
Definition installFailed position total now t0 tParse:=text("install failed at "%string)++digits position++
 text("/"%string)++digits total++text(" t="%string)++secs(now-t0)++text("s (install "%string)++secs(now-tParse)++text("s)"%string).
Definition installSummary now t0 tParse:=text("done: parse "%string)++secs(tParse-t0)++text("s, install "%string)++
 secs(now-tParse)++text("s, check not reached t="%string)++secs(now-t0)++text("s"%string).
Definition installDone total pending tCheck t0 tParse:=text("install done: "%string)++digits total++text("/"%string)++digits total++
 text(" declarations installed, "%string)++digits pending++text(" checks pending t="%string)++secs(tCheck-t0)++
 text("s (install "%string)++secs(tCheck-tParse)++text("s)"%string).
Definition marked tMark tCheck:=text("persistent mark "%string)++secs(tMark-tCheck)++text("s"%string).
Definition checkFailed position now t0 tCheck:=text("check failed at fold position "%string)++digits position++
 text(" t="%string)++secs(now-t0)++text("s (check "%string)++secs(now-tCheck)++text("s)"%string).
Definition checkDone pending now t0 tCheck:=text("check done: "%string)++digits pending++text("/"%string)++digits pending++
 text(" t="%string)++secs(now-t0)++text("s (check "%string)++secs(now-tCheck)++text("s)"%string).
Definition checkSummary now t0 tParse tCheck workers:=text("done: parse "%string)++secs(tParse-t0)++
 text("s, install "%string)++secs(tCheck-tParse)++text("s, check "%string)++secs(now-tCheck)++
 text("s, "%string)++digits workers++text(" worker"%string)++(if workers=?1 then[]else text("s"%string))++
 text(" t="%string)++secs(now-t0)++text("s"%string).
Definition installReport tI0 tI1 st:=SourceStats.mkPoolRep(text("install (main thread)"%string))1 None tI0 tI1[st].
Definition checkReport tC0 tC1 st:=SourceStats.mkPoolRep(text("check (one worker)"%string))1 None tC0 tC1[st].
Theorem serial_workers jobs pending:jobs<=1->Nat.max 1(Nat.min jobs pending)=1.
Proof. intro Bound;apply Nat.max_l; eapply Nat.le_trans;[apply Nat.le_min_l|exact Bound]. Qed.
End SourcePhaseText.
Print Assumptions SourcePhaseText.serial_workers.
