module

public import PQZcash.Hash.Blake3

@[expose] public section

/-!
# BLAKE3 of a byte array

`Mode.root` hashes a list of bytes. The compiled circuit of a Hinoki key is 292 MB, and the list
of its bytes is far larger than the bytes. `Mode.rootOfBytes` hashes a byte array chunk by chunk,
without that list, and `Mode.rootOfBytes_eq` says that it is the root that `Mode.root` gives for
the array's bytes. So this is a way to compute the hash, and not another definition of it.

The chaining value of a chunk depends on that chunk alone, so the chunks are hashed in runs,
each run in a task of its own (`chunkTasks`). The tree is then built from the chaining values in
order, as `rootFrom` builds it (`rootFrom_eq`).
-/

namespace PQZcash.Hash.Blake3

/-- Chunk `i` of a byte array: its bytes from byte `1024 * i`, 1024 of them at most. -/
def chunkOfBytes (bytes : ByteArray) (i : ℕ) : List UInt8 :=
  (bytes.extract (1024 * i) (1024 * (i + 1))).data.toList

/-- Chunk `i` of a byte array is chunk `i` of the list of its bytes. -/
theorem chunkOfBytes_eq (bytes : ByteArray) (i : ℕ) :
    chunkOfBytes bytes i = (bytes.data.toList.drop (1024 * i)).take 1024 := by
  rw [chunkOfBytes, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    show 1024 * (i + 1) - 1024 * i = 1024 by omega]

/-- The chaining value of chunk `i` of a byte array. -/
def chunkValueOfBytes (key : Vector UInt32 8) (flags : UInt32) (bytes : ByteArray) (i : ℕ) :
    Vector UInt32 8 :=
  (chunkNode key flags i (chunkOfBytes bytes i)).chainingValue

/-- The chaining values of the `count` chunks of a byte array from chunk `first` on. -/
def chunkValuesOfBytes (key : Vector UInt32 8) (flags : UInt32) (bytes : ByteArray)
    (first count : ℕ) : List (Vector UInt32 8) :=
  (List.range count).map fun i => chunkValueOfBytes key flags bytes (first + i)

/-- They are the chaining values of the same chunks of the list of the array's bytes. -/
theorem chunkValuesOfBytes_eq (key : Vector UInt32 8) (flags : UInt32) (bytes : ByteArray)
    (first count : ℕ) :
    chunkValuesOfBytes key flags bytes first count
      = chunkValues key flags count first (bytes.data.toList.drop (1024 * first)) := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih =>
    have hrest : chunkValuesOfBytes key flags bytes first (count + 1)
        = chunkValueOfBytes key flags bytes first
          :: chunkValuesOfBytes key flags bytes (first + 1) count := by
      rw [chunkValuesOfBytes, chunkValuesOfBytes, List.range_succ_eq_map, List.map_cons,
        List.map_map, Nat.add_zero]
      refine congrArg _ (List.map_congr_left fun i _ => ?_)
      rw [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 i]
    rw [hrest, ih, chunkValues, List.drop_drop, chunkValueOfBytes, chunkOfBytes_eq,
      show 1024 * first + 1024 = 1024 * (first + 1) by omega]

/-- The chaining values of `a` chunks and of the `b` after them are those of the `a + b`. -/
theorem chunkValuesOfBytes_add (key : Vector UInt32 8) (flags : UInt32) (bytes : ByteArray)
    (first a b : ℕ) :
    chunkValuesOfBytes key flags bytes first (a + b)
      = chunkValuesOfBytes key flags bytes first a
        ++ chunkValuesOfBytes key flags bytes (first + a) b := by
  rw [chunkValuesOfBytes, chunkValuesOfBytes, chunkValuesOfBytes, List.range_add, List.map_append,
    List.map_map]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  rw [Function.comp_apply, Nat.add_assoc]

/-- Tasks that hash the `count` chunks of a byte array from chunk `first` on, in runs of `run`
chunks, one task for each run. `fuel` bounds the number of runs, and `count` is enough of it. -/
def chunkTasks (key : Vector UInt32 8) (flags : UInt32) (bytes : ByteArray) (run : ℕ) :
    ℕ → ℕ → ℕ → List (Task (List (Vector UInt32 8)))
  | 0, _, _ => []
  | _, _, 0 => []
  | fuel + 1, first, count + 1 =>
    let length := min (run + 1) (count + 1)
    Task.spawn (fun _ => chunkValuesOfBytes key flags bytes first length)
      :: chunkTasks key flags bytes run fuel (first + length) (count + 1 - length)

/-- The tasks give the chaining values of the chunks, in order. -/
theorem flatMap_get_chunkTasks (key : Vector UInt32 8) (flags : UInt32) (bytes : ByteArray)
    (run : ℕ) {fuel count : ℕ} (h : count ≤ fuel) (first : ℕ) :
    (chunkTasks key flags bytes run fuel first count).flatMap Task.get
      = chunkValuesOfBytes key flags bytes first count := by
  induction fuel generalizing first count with
  | zero =>
    obtain rfl : count = 0 := by omega
    rfl
  | succ fuel ih =>
    cases count with
    | zero => rfl
    | succ count =>
      have hlength : min (run + 1) (count + 1) + (count + 1 - min (run + 1) (count + 1))
          = count + 1 := by omega
      have hadd := chunkValuesOfBytes_add key flags bytes first (min (run + 1) (count + 1))
        (count + 1 - min (run + 1) (count + 1))
      rw [hlength] at hadd
      rw [chunkTasks, List.flatMap_cons, ih (by omega), hadd]
      rfl

/-- The root of the tree of a byte array, for a key and flags: the chunks before the last are
hashed in tasks, 1024 chunks to a task, and the tree is built from their chaining values. -/
def rootNodeOfBytes (key : Vector UInt32 8) (flags : UInt32) (bytes : ByteArray) : Node :=
  let more := (bytes.size - 1) / 1024
  let values := (chunkTasks key flags bytes 1023 more 0 more).flatMap Task.get
  finish key flags (values.foldl (push key flags) [])
    (chunkNode key flags more (chunkOfBytes bytes more))

/-- **Hashing a byte array chunk by chunk gives the root of its bytes.** -/
theorem rootNodeOfBytes_eq (key : Vector UInt32 8) (flags : UInt32) (bytes : ByteArray) :
    rootNodeOfBytes key flags bytes = rootNode key flags bytes.data.toList := by
  have hlength : bytes.data.toList.length = bytes.size := by
    rw [Array.length_toList, ByteArray.size_data]
  have hlast : chunkOfBytes bytes ((bytes.size - 1) / 1024)
      = bytes.data.toList.drop (1024 * ((bytes.size - 1) / 1024)) := by
    rw [chunkOfBytes_eq]
    exact List.take_of_length_le (by rw [List.length_drop, hlength]; omega)
  rw [rootNode, rootFrom_eq, hlength, Nat.zero_add, rootNodeOfBytes,
    flatMap_get_chunkTasks _ _ _ _ (Nat.le_refl _), chunkValuesOfBytes_eq, hlast, Nat.mul_zero,
    List.drop_zero]

/-- The root of the tree of a byte array in a mode. Its `Node.digest` is the hash. -/
def Mode.rootOfBytes (mode : Mode) (bytes : ByteArray) : Node :=
  rootNodeOfBytes mode.key mode.flags bytes

/-- **`Mode.rootOfBytes` is `Mode.root` on the array's bytes.** -/
theorem Mode.rootOfBytes_eq (mode : Mode) (bytes : ByteArray) :
    mode.rootOfBytes bytes = mode.root bytes.data.toList :=
  rootNodeOfBytes_eq mode.key mode.flags bytes

end PQZcash.Hash.Blake3
