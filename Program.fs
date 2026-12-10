open System
open System.Threading

type SortAlgorithm =
    | Bubble
    | Insertion
    | Selection
    | Quick
    | Merge
    | Heap
    | Shell
    | Radix
    | Bucket
    | Bogo
    | Stalin

type CliOptions =
    { Algorithm: SortAlgorithm
      Count: int
      MaxBogoAttempts: int64 }

let parseArgs (args: string[]) : Result<CliOptions, string> =
    let rec loop i algo count maxBogo =
        if i >= args.Length then
            Ok
                { Algorithm = algo
                  Count = count
                  MaxBogoAttempts = maxBogo }
        else
            match args.[i] with
            | "sort" -> loop (i + 1) algo count maxBogo
            | "-option" when i + 1 < args.Length ->
                match args.[i + 1].ToLowerInvariant() with
                | "bubble" -> loop (i + 2) Bubble count maxBogo
                | "insertion" -> loop (i + 2) Insertion count maxBogo
                | "selection" -> loop (i + 2) Selection count maxBogo
                | "quick" -> loop (i + 2) Quick count maxBogo
                | "merge" -> loop (i + 2) Merge count maxBogo
                | "heap" -> loop (i + 2) Heap count maxBogo
                | "shell" -> loop (i + 2) Shell count maxBogo
                | "radix" -> loop (i + 2) Radix count maxBogo
                | "bucket" -> loop (i + 2) Bucket count maxBogo
                | "bogo" -> loop (i + 2) Bogo count maxBogo
                | "stalin" -> loop (i + 2) Stalin count maxBogo
                | other -> Error $"未対応のアルゴリズムです: {other}"
            | "-n" when i + 1 < args.Length ->
                match Int32.TryParse(args.[i + 1]) with
                | true, n when n > 1 -> loop (i + 2) algo n maxBogo
                | _ -> Error "-n には 2 以上の整数を指定してください"
            | "-bogo-max" when i + 1 < args.Length ->
                match Int64.TryParse(args.[i + 1]) with
                | true, m when m > 0L -> loop (i + 2) algo count m
                | _ -> Error "-bogo-max には 1 以上の整数を指定してください"
            | unknown -> Error $"不明な引数です: {unknown}"

    loop 0 Bubble 100 500_000L

/// 現在の配列の転倒数（まだ逆転しているペアの総数 = 必要な隣接移動回数）
let countInversions (data: int[]) =
    let mutable inv = 0L
    for i in 0 .. data.Length - 2 do
        for j in i + 1 .. data.Length - 1 do
            if data.[i] > data.[j] then
                inv <- inv + 1L
    inv

let renderProgress (doneWork: int64) (totalWork: int64) (extraInfo: string) =
    let width = 25
    let ratio =
        if totalWork <= 0L then 1.0
        else float doneWork / float totalWork |> max 0.0 |> min 1.0
    let percent = int (Math.Floor(ratio * 100.0))
    let filled = int (Math.Round(ratio * float width))
    let bar = String('#', filled) + String('.', width - filled)
    $"\r[{bar}] {percent,3}%% ({doneWork}/{totalWork}) {extraInfo}"

let renderStalinProgress (checkedCount: int) (totalCount: int) (survivors: int) (purged: int) =
    let width = 25
    let ratio =
        if totalCount <= 0 then 1.0
        else float checkedCount / float totalCount |> max 0.0 |> min 1.0
    let percent = int (Math.Floor(ratio * 100.0))
    let filled = int (Math.Round(ratio * float width))
    let bar = String('#', filled) + String('.', width - filled)
    let orderRate =
        if checkedCount <= 0 then 100.0
        else (float survivors / float checkedCount) * 100.0
    $"\r[{bar}] {percent,3}%% | 審査: {checkedCount}/{totalCount} | 生存: {survivors} | 粛清: {purged} | 秩序維持率: {orderRate:F1}%%"

/// 任意の配列操作後に現在の転倒数から進捗を通知するヘルパー
let notifyCurrentState (data: int[]) (totalInversions: int64) (onProgress: int64 -> int64 -> string -> unit) =
    let currentInv = countInversions data
    let doneWork = max 0L (totalInversions - currentInv)
    onProgress doneWork totalInversions ""

// ソートアルゴリズム
// バブルソート
let sortBubble (data: int[]) totalInv onProgress =
    for i in 0 .. data.Length - 2 do
        for j in 0 .. data.Length - 2 - i do
            if data.[j] > data.[j + 1] then
                let tmp = data.[j]
                data.[j] <- data.[j + 1]
                data.[j + 1] <- tmp
                notifyCurrentState data totalInv onProgress

let sortInsertion (data: int[]) totalInv onProgress =
    for i in 1 .. data.Length - 1 do
        let mutable j = i
        while j > 0 && data.[j - 1] > data.[j] do
            let tmp = data.[j - 1]
            data.[j - 1] <- data.[j]
            data.[j] <- tmp
            j <- j - 1
            notifyCurrentState data totalInv onProgress

let sortSelection (data: int[]) totalInv onProgress =
    for i in 0 .. data.Length - 2 do
        let mutable minIdx = i
        for j in i + 1 .. data.Length - 1 do
            if data.[j] < data.[minIdx] then
                minIdx <- j
        if minIdx <> i then
            let tmp = data.[i]
            data.[i] <- data.[minIdx]
            data.[minIdx] <- tmp
            notifyCurrentState data totalInv onProgress

let sortQuick (data: int[]) totalInv onProgress =
    let swap i j =
        if i <> j then
            let tmp = data.[i]
            data.[i] <- data.[j]
            data.[j] <- tmp
            notifyCurrentState data totalInv onProgress

    let rec qsort low high =
        if low < high then
            let pivot = data.[high]
            let mutable i = low - 1
            for j in low .. high - 1 do
                if data.[j] <= pivot then
                    i <- i + 1
                    swap i j
            swap (i + 1) high
            let p = i + 1
            qsort low (p - 1)
            qsort (p + 1) high

    qsort 0 (data.Length - 1)

let sortMerge (data: int[]) totalInv onProgress =
    let aux = Array.copy data

    let merge left mid right =
        for k in left .. right do
            aux.[k] <- data.[k]
        let mutable i = left
        let mutable j = mid + 1
        let mutable k = left
        while i <= mid && j <= right do
            if aux.[i] <= aux.[j] then
                data.[k] <- aux.[i]
                i <- i + 1
            else
                data.[k] <- aux.[j]
                j <- j + 1
            k <- k + 1
            notifyCurrentState data totalInv onProgress

        while i <= mid do
            data.[k] <- aux.[i]
            i <- i + 1
            k <- k + 1
            notifyCurrentState data totalInv onProgress

        while j <= right do
            data.[k] <- aux.[j]
            j <- j + 1
            k <- k + 1
            notifyCurrentState data totalInv onProgress

    let rec msort left right =
        if left < right then
            let mid = left + (right - left) / 2
            msort left mid
            msort (mid + 1) right
            merge left mid right

    msort 0 (data.Length - 1)

let sortHeap (data: int[]) totalInv onProgress =
    let n = data.Length

    let swap i j =
        if i <> j then
            let tmp = data.[i]
            data.[i] <- data.[j]
            data.[j] <- tmp
            notifyCurrentState data totalInv onProgress

    let rec siftDown root endIdx =
        let mutable current = root
        let mutable continueLoop = true
        while continueLoop do
            let left = 2 * current + 1
            let right = left + 1
            let mutable maxIdx = current
            if left <= endIdx && data.[left] > data.[maxIdx] then
                maxIdx <- left
            if right <= endIdx && data.[right] > data.[maxIdx] then
                maxIdx <- right
            if maxIdx <> current then
                swap current maxIdx
                current <- maxIdx
            else
                continueLoop <- false

    for i in (n / 2 - 1) .. -1 .. 0 do
        siftDown i (n - 1)

    for endIdx in (n - 1) .. -1 .. 1 do
        swap 0 endIdx
        siftDown 0 (endIdx - 1)

let sortShell (data: int[]) totalInv onProgress =
    let n = data.Length
    let mutable gap = n / 2
    while gap > 0 do
        for i in gap .. n - 1 do
            let mutable j = i
            while j >= gap && data.[j - gap] > data.[j] do
                let tmp = data.[j - gap]
                data.[j - gap] <- data.[j]
                data.[j] <- tmp
                j <- j - gap
                notifyCurrentState data totalInv onProgress
        gap <- gap / 2

/// 10進 LSD 基数ソート（非負整数向け）
let sortRadix (data: int[]) totalInv onProgress =
    if data.Length > 1 then
        let maxVal = Array.max data
        let mutable exp = 1
        while maxVal / exp > 0 do
            let buckets = Array.init 10 (fun _ -> ResizeArray<int>())
            for v in data do
                let digit = (v / exp) % 10
                buckets.[digit].Add(v)

            let mutable idx = 0
            for b in 0 .. 9 do
                for v in buckets.[b] do
                    data.[idx] <- v
                    idx <- idx + 1
                    notifyCurrentState data totalInv onProgress

            exp <- exp * 10

/// バケットソート
let sortBucket (data: int[]) totalInv onProgress =
    if data.Length > 1 then
        let bucketCount = 10
        let minVal = Array.min data
        let maxVal = Array.max data
        let span = max 1 (maxVal - minVal + 1)
        let buckets = Array.init bucketCount (fun _ -> ResizeArray<int>())

        for v in data do
            let bIdx =
                let raw = ((v - minVal) * bucketCount) / span
                max 0 (min (bucketCount - 1) raw)
            buckets.[bIdx].Add(v)

        for b in 0 .. bucketCount - 1 do
            let arr = buckets.[b].ToArray()
            for i in 1 .. arr.Length - 1 do
                let mutable j = i
                while j > 0 && arr.[j - 1] > arr.[j] do
                    let tmp = arr.[j - 1]
                    arr.[j - 1] <- arr.[j]
                    arr.[j] <- tmp
                    j <- j - 1
            buckets.[b].Clear()
            buckets.[b].AddRange(arr)

        let mutable idx = 0
        for b in 0 .. bucketCount - 1 do
            for v in buckets.[b] do
                data.[idx] <- v
                idx <- idx + 1
                notifyCurrentState data totalInv onProgress

/// ボゴソート（シャッフルを繰り返して揃うまで祈る）
let sortBogo (data: int[]) totalInv maxAttempts (onProgress: int64 -> int64 -> string -> unit) =
    let rng = Random()
    let mutable attempts = 0L
    let mutable bestDone = 0L

    let shuffle () =
        for i in data.Length - 1 .. -1 .. 1 do
            let j = rng.Next(0, i + 1)
            let tmp = data.[i]
            data.[i] <- data.[j]
            data.[j] <- tmp

    let mutable currentInv = countInversions data
    bestDone <- max 0L (totalInv - currentInv)
    onProgress bestDone totalInv "| 試行: 0"

    while currentInv > 0L && attempts < maxAttempts do
        shuffle ()
        attempts <- attempts + 1L
        currentInv <- countInversions data
        let doneNow = max 0L (totalInv - currentInv)
        if doneNow > bestDone then
            bestDone <- doneNow

        if attempts % 250L = 0L || currentInv = 0L then
            onProgress bestDone totalInv $"| 試行: {attempts} (今回残: {currentInv})"

    if currentInv > 0L then
        onProgress bestDone totalInv $"| 中断（上限 {maxAttempts} 回到達）"

/// スターリンソート（転倒数を数えず、不穏分子を粛清しながら秩序を保つ）
let sortStalin (data: int[]) (onProgress: string -> unit) : int[] =
    if data.Length = 0 then
        [||]
    else
        let survivors = ResizeArray<int>()
        let mutable currentMax = data.[0]
        survivors.Add(currentMax)
        let mutable purgedCount = 0

        onProgress (renderStalinProgress 1 data.Length survivors.Count purgedCount)

        for i in 1 .. data.Length - 1 do
            let candidate = data.[i]
            if candidate >= currentMax then
                survivors.Add(candidate)
                currentMax <- candidate
            else
                purgedCount <- purgedCount + 1

            onProgress (renderStalinProgress (i + 1) data.Length survivors.Count purgedCount)

        survivors.ToArray()

let sortWithProgress
    (algo: SortAlgorithm)
    (data: int[])
    (maxBogoAttempts: int64)
    (onProgress: int64 -> int64 -> string -> unit)
    (onRawLine: string -> unit)
    : int[] =
    match algo with
    | Stalin ->
        sortStalin data onRawLine
    | _ ->
        let totalInv = countInversions data
        onProgress 0L totalInv ""
        let resultData =
            match algo with
            | Bubble -> sortBubble data totalInv onProgress; data
            | Insertion -> sortInsertion data totalInv onProgress; data
            | Selection -> sortSelection data totalInv onProgress; data
            | Quick -> sortQuick data totalInv onProgress; data
            | Merge -> sortMerge data totalInv onProgress; data
            | Heap -> sortHeap data totalInv onProgress; data
            | Shell -> sortShell data totalInv onProgress; data
            | Radix -> sortRadix data totalInv onProgress; data
            | Bucket -> sortBucket data totalInv onProgress; data
            | Bogo -> sortBogo data totalInv maxBogoAttempts onProgress; data
            | Stalin -> failwith "unreachable"

        let finalInv = countInversions resultData
        if finalInv = 0L then
            onProgress totalInv totalInv ""
        resultData

[<EntryPoint>]
let main args =
    match parseArgs args with
    | Error msg ->
        eprintfn $"エラー: {msg}"
        1
    | Ok opts ->
        if opts.Algorithm = Bogo && opts.Count > 7 then
            printfn $"注意: bogo で -n {opts.Count} は終わらない可能性が非常に高いです（まずは -n 4〜6 推奨）。"

        let rng = Random(42)
        let data = Array.init opts.Count (fun _ -> rng.Next(1, 10000))

        let sleepMs =
            match opts.Algorithm with
            | Bogo -> 0
            | _ when opts.Count <= 120 -> 2
            | _ -> 0

        let sorted =
            sortWithProgress
                opts.Algorithm
                data
                opts.MaxBogoAttempts
                (fun doneWork totalWork extra ->
                    renderProgress doneWork totalWork extra |> printf "%s"
                    if sleepMs > 0 then Thread.Sleep(sleepMs))
                (fun raw ->
                    printf "%s" raw
                    if sleepMs > 0 then Thread.Sleep(sleepMs))

        printfn ""
        match opts.Algorithm with
        | Stalin ->
            printfn $"完了！配列の秩序は保たれました（生存: {sorted.Length} 件 / 粛清: {opts.Count - sorted.Length} 件）"
        | _ ->
            let finalInv = countInversions sorted
            printfn $"完了！残り転倒数: {finalInv}"
        0