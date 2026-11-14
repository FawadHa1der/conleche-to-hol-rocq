(** Actual gathered finish outputs and streamLoop publication guard. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ExportRoundsWindow ExportRoundsCounters ExportRoundsFinishing ExportRoundsGlobal ExportRoundsByteWindow
 ExportOwnerEquality ExportOwnerGather ExportOwnerBegin ExportOwnerAcceptedWindow.
Import ListNotations ExportRoundsGlobal.
Unset Implicit Arguments.
Module ExportOwnerCommit.
Definition guard width g bs W:=(0<?length bs)&&ExportRoundsCounters.beq(ExportRoundsWindow.c0 W)(counters g)&&
 (total g+ExportRoundsByteWindow.byteSize bs<?width).
Definition run defaults width g bs vs W replies:option GSt:=
 match ExportOwnerGather.go ExportRoundsFinishing.FinPart(ExportRoundsFinishing.FinOK defaults width(prior g)W(length bs))bs replies(fun _=>None)[]with
 |None=>None|Some ps=>if guard width g bs W then Some(ExportOwnerAcceptedWindow.next width g bs W vs ps)else None end.
Theorem successful defaults width g bs vs W nr replies next:GOK width g->
 ExportOwnerBegin.Runs defaults width(prior g)(counters g)bs(Some(vs,W,nr))->
 run defaults width g bs vs W replies=Some next->GOK width next.
Proof.
 intros Global Begin Run;unfold run in Run.
 destruct(ExportOwnerGather.go ExportRoundsFinishing.FinPart(ExportRoundsFinishing.FinOK defaults width(prior g)W(length bs))bs replies(fun _=>None)[])as[ps|]eqn:Finish;[|discriminate].
 destruct(guard width g bs W)eqn:Guard;[|discriminate];injection Run as Equal;subst next.
 unfold guard in Guard;apply andb_true_iff in Guard as[Left Size];apply andb_true_iff in Left as[Positive Start].
 apply Nat.ltb_lt in Positive,Size.
 destruct(ExportOwnerBegin.successful defaults width(prior g)(counters g)bs vs W nr Begin)as[rs[Gather[Initial Rounds]]].
 eapply ExportOwnerAcceptedWindow.accepted; eassumption.
Qed.
End ExportOwnerCommit.
Print Assumptions ExportOwnerCommit.successful.
