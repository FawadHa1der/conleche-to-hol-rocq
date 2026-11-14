(** The source finished-table page representation and exact lookup controls.
    Physical Array operations are represented by their checked list content. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax Frontend ExportRoundsRuns ExportRoundsCounters.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsPages.
Record Pages(A:Type):=mkPages{pages:list(list A);runs:list ExportRoundsRuns.Run;count:nat}.
Arguments pages{A}_ .
Arguments runs{A}_ .
Arguments count{A}_ .
Definition atRank A(p:Pages A)r:=match nth_error(pages p)(Nat.shiftr r 12)with
 |Some page=>nth_error page(Nat.land r 4095)|None=>None end.
Definition rank A(p:Pages A)j:=
 let c:=if length(runs p)<?2 then 0 else ExportRoundsRuns.runFind(runs p)j 0(length(runs p))in
 match nth_error(runs p)c with Some r=>ExportRoundsRuns.rank r j|None=>None end.
Definition get A(p:Pages A)j:=match rank A p j with Some r=>atRank A p r|None=>None end.
Record Prior:=mkPrior{names:Pages Name;levels:Pages Level;expressions:Pages Expr}.
Definition tabs p:=ExportRoundsCounters.mkTabs(get _ (names p))(get _ (levels p))(get _ (expressions p)).
Definition initial:=mkPrior(mkPages Name[[NAnon]][ExportRoundsRuns.mkRun 0 1 0]1)
 (mkPages Level[[LZero]][ExportRoundsRuns.mkRun 0 1 0]1)(mkPages Expr[][]0).
Lemma shift r:Nat.shiftr r 12=r/4096.
Proof. rewrite Nat.shiftr_div_pow2;reflexivity. Qed.
Lemma mask r:Nat.land r 4095=r mod 4096.
Proof. change(Nat.land r(Nat.ones 12)=r mod(2^12));apply Nat.land_ones. Qed.
Theorem page_index A(p:Pages A)r:atRank A p r=match nth_error(pages p)(r/4096)with
 |Some page=>nth_error page(r mod 4096)|None=>None end.
Proof. unfold atRank;rewrite shift,mask;reflexivity. Qed.
End ExportRoundsPages.
Print Assumptions ExportRoundsPages.page_index.
