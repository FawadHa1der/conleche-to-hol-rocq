(** Driver.peakRss's exact text selection and conversion.  A malformed
    first VmHWM line invokes pinned String.toNat!'s panic.  It must not be
    confused with the caught readFile IO error or with a later valid line. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceStats SourceCliArgs SourceCliNat.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStatsRss.
Module S:=SourceStats.
Inductive Result:=Absent|Present(value:S.Text)|Panic.
Definition whitespace c:=(c=?32)||(c=?9)||(c=?13)||(c=?10).
Fixpoint dropWhile(f:nat->bool)(xs:list nat):=match xs with
 |[]=>[]|x::rest=>if f x then dropWhile f rest else xs end.
Fixpoint takeWhile(f:nat->bool)(xs:list nat):=match xs with
 |[]=>[]|x::rest=>if f x then x::takeWhile f rest else[]end.
Definition trim xs:=rev(dropWhile whitespace(rev(dropWhile whitespace xs))).
Fixpoint splitLinesAux(xs current:list nat)(done:list(list nat)):=match xs with
 |[]=>rev(rev current::done)
 |x::rest=>if x=?10 then splitLinesAux rest[](rev current::done)else splitLinesAux rest(x::current)done end.
Definition splitLines xs:=splitLinesAux xs[][].
Definition gib kb:=let x:=kb*100/1048576 in S.digits(x/100)++S.text("."%string)++
 S.digits((x mod 100)/10)++S.digits(x mod 10)++S.text(" GiB"%string).
Definition line(xs:S.Text):option Result:=match SourceCliArgs.strip(S.text("VmHWM:"%string))xs with
 |None=>None|Some rest=>Some(match SourceCliNat.toNat(takeWhile SourceCliNat.digit(trim rest))with
   |None=>Panic|Some kb=>Present(gib kb)end)end.
Fixpoint lines(xs:list S.Text):Result:=match xs with
 |[]=>Absent|s::rest=>match line s with None=>lines rest|Some result=>result end end.
Definition parse xs:=lines(splitLines xs).
Definition fromRead(reply:S.Text+S.Text):Result:=match reply with inl _=>Absent|inr xs=>parse xs end.
Theorem read_error error:fromRead(inl error)=Absent.
Proof. reflexivity. Qed.
Theorem first_match prefix suffix result:line prefix=Some result->lines(prefix::suffix)=result.
Proof. intro Match;cbn[lines];rewrite Match;reflexivity. Qed.
Theorem skip_unmatched prefix suffix:Forall(fun s=>line s=None)prefix->lines(prefix++suffix)=lines suffix.
Proof. intro Misses;induction Misses;cbn[app lines];[reflexivity|rewrite H;exact IHMisses]. Qed.
Theorem malformed_first prefix suffix:
 SourceCliArgs.strip(S.text("VmHWM:"%string))prefix=Some[]->lines(prefix::suffix)=Panic.
Proof. intro Empty;cbn[lines];unfold line;rewrite Empty;reflexivity. Qed.
End SourceStatsRss.
Print Assumptions SourceStatsRss.first_match.
Print Assumptions SourceStatsRss.malformed_first.
