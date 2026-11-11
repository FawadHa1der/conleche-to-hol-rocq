(** The 19 concrete record layouts from pinned ConAgua/Layout.lean and
    Arena/*Refine.lean; tags are ConRon/Arena/Handle.lean's finite encodings. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSchemas.
Inductive constructor := CLit | CApp | CSort | CConst | CLet | CBVar | CFVar | CLam | CForall | CProj | CZero | CSucc | CMax | CIMax | CParam | CLevels | CAnon | CStr | CNum.
Definition allConstructors := [CLit;CApp;CSort;CConst;CLet;CBVar;CFVar;CLam;CForall;CProj;CZero;CSucc;CMax;CIMax;CParam;CLevels;CAnon;CStr;CNum].
Definition constructorKind c := match c with
  | CLit => ExprKind
  | CApp => ExprKind
  | CSort => ExprKind
  | CConst => ExprKind
  | CLet => ExprKind
  | CBVar => ExprKind
  | CFVar => ExprKind
  | CLam => ExprKind
  | CForall => ExprKind
  | CProj => ExprKind
  | CZero => LevelKind
  | CSucc => LevelKind
  | CMax => LevelKind
  | CIMax => LevelKind
  | CParam => LevelKind
  | CLevels => LevelsKind
  | CAnon => NameKind
  | CStr => NameKind
  | CNum => NameKind
end.
Definition constructorSchema c := match c with
  | CLit => Schema 2 3 (W 4) (W 2) (HW 8) false
  | CApp => Schema 4 5 (W 1) (W 4) (HW 4) true
  | CSort => Schema 16 17 (W 1) (W 16) (HW 2) false
  | CConst => Schema 18 19 (W 1) (W 18) (HW 3) false
  | CLet => Schema 20 21 (W 2) (W 20) (HW 7) false
  | CBVar => Schema 22 23 (W 1) (W 22) (HW 0) false
  | CFVar => Schema 25 26 (W 2) (W 26) (HW 1) false
  | CLam => Schema 27 28 (W 1) (W 28) (HW 5) false
  | CForall => Schema 29 30 (W 1) (W 30) (HW 6) false
  | CProj => Schema 31 32 (W 2) (W 32) (HW 9) false
  | CZero => Schema 8 9 (W 1) (W 8) (HW 0) false
  | CSucc => Schema 6 7 (W 1) (W 6) (HW 1) false
  | CMax => Schema 10 11 (W 1) (W 10) (HW 2) false
  | CIMax => Schema 12 13 (W 1) (W 12) (HW 3) false
  | CParam => Schema 14 15 (W 1) (W 14) (HW 4) false
  | CLevels => Schema 39 40 (W 3) (W 40) (HW 0) false
  | CAnon => Schema 33 34 (W 1) (W 34) (HW 0) false
  | CStr => Schema 35 36 (W 4) (W 36) (HW 1) false
  | CNum => Schema 37 38 (W 2) (W 38) (HW 2) false
end.
Theorem constructor_schema_wf c : SchemaWF (constructorSchema c).
Proof. destruct c; constructor; vm_compute; intuition discriminate. Qed.
Theorem constructor_control_room c : U (countAddress (constructorSchema c))+2<=256.
Proof. destruct c; vm_compute; intuition discriminate. Qed.
Theorem constructor_list_complete c : In c allConstructors.
Proof. destruct c; cbn; tauto. Qed.
Theorem constructor_slot_not_ctl c : slotArray (constructorSchema c)<>1%nat.
Proof. exact (slots_ctl_distinct _ (constructor_schema_wf c)). Qed.
Theorem constructor_shapes c : wideRecords (constructorSchema c)=true <-> c=CApp.
Proof. destruct c; cbn; intuition discriminate. Qed.
Print Assumptions constructor_schema_wf.
End AguaLArenaSchemas.
