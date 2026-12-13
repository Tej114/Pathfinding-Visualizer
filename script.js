const randomMazeBtn = document.getElementById("randomMazeBtn");

const visualizeAstarBtn = document.getElementById("visualizeAstarBtn");
const visualizeDijkstraBtn = document.getElementById("visualizeDijkstraBtn");
const visualizeDfsBtn = document.getElementById("visualizeDfsBtn");
const visualizeGreedyBtn = document.getElementById("visualizeGreedyBtn");
const visualizeBtn = document.getElementById("visualizeBtn");

const visualizeBiAstarBtn = document.getElementById("visualizeBiAstarBtn");
const compareAlgorithmsBtn = document.getElementById("compareAlgorithmsBtn");
const comparisonResults = document.getElementById("comparisonResults");
const comparisonTableBody = document.getElementById("comparisonTableBody");
const closeComparisonBtn = document.getElementById("closeComparisonBtn");

const modeStatus = document.getElementById("modeStatus");
const modeValue = document.getElementById("modeValue");

const result = document.getElementById("result");
const resultCard = document.getElementById("resultCard");

const algorithm = document.getElementById("algorithm");
const algorithmIcon = document.getElementById("algorithmIcon");
const algorithmHint = document.getElementById("algorithmHint");

const visitedCount = document.getElementById("visitedCount");
const pathLength = document.getElementById("pathLength");

const clearBtn = document.getElementById("clearBtn");
const resetBtn = document.getElementById("resetBtn");

const wallBtn = document.getElementById("wallBtn");
const startBtn = document.getElementById("startBtn");
const endBtn = document.getElementById("endBtn");

const gridElement = document.getElementById("grid");
const gridOverlay = document.getElementById("grid-overlay");

const rows = 20;
const cols = 20;

const grid = [];

let mode = "wall";
let startNode = null;
let endNode = null;

let isRunning = false;
let animationTimers = [];

let isMouseDown = false;
let wallAction = true;


/* =====================================
   NODE CREATION
===================================== */

function createNode(row, col) {

    return {
        row,
        col,

        isWall: false,
        isVisited: false,

        isStart: false,
        isEnd: false,

        distance: Infinity,

        gCost: Infinity,
        hCost: 0,
        fCost: Infinity,

        previousNode: null,

        element: null
    };
}


/* =====================================
   NEIGHBORS
===================================== */

function getNeighbors(node) {

    const neighbors = [];

    const row = node.row;
    const col = node.col;

    if (row > 0) {
        neighbors.push(grid[row - 1][col]);
    }

    if (row < rows - 1) {
        neighbors.push(grid[row + 1][col]);
    }

    if (col > 0) {
        neighbors.push(grid[row][col - 1]);
    }

    if (col < cols - 1) {
        neighbors.push(grid[row][col + 1]);
    }

    return neighbors;
}


/* =====================================
   HEURISTIC
===================================== */

function manhattanDistance(node, endNode) {

    return Math.abs(node.row - endNode.row)
         + Math.abs(node.col - endNode.col);
}


/* =====================================
   BFS
===================================== */

function bfs(start, end) {

    const queue = [start];
    const visitedNodes = [];

    let queueIndex = 0;

    start.isVisited = true;
    start.distance = 0;

    while (queueIndex < queue.length) {

        const current = queue[queueIndex++];

        visitedNodes.push(current);

        if (current === end) {
            break;
        }

        for (const neighbor of getNeighbors(current)) {

            if (
                neighbor.isWall ||
                neighbor.isVisited
            ) {
                continue;
            }

            neighbor.isVisited = true;

            neighbor.distance =
                current.distance + 1;

            neighbor.previousNode = current;

            queue.push(neighbor);
        }
    }

    return visitedNodes;
}


/* =====================================
   DFS
===================================== */

function dfs(start, end) {

    const stack = [start];
    const visitedNodes = [];

    start.isVisited = true;
    start.distance = 0;

    while (stack.length > 0) {

        const current = stack.pop();

        visitedNodes.push(current);

        if (current === end) {
            break;
        }

        const neighbors =
            getNeighbors(current).reverse();

        for (const neighbor of neighbors) {

            if (
                neighbor.isWall ||
                neighbor.isVisited
            ) {
                continue;
            }

            neighbor.isVisited = true;

            neighbor.distance =
                current.distance + 1;

            neighbor.previousNode = current;

            stack.push(neighbor);
        }
    }

    return visitedNodes;
}


/* =====================================
   GREEDY BEST FIRST
===================================== */

function greedyBestFirstSearch(start, end) {

    const openList = [start];
    const visitedNodes = [];

    start.isVisited = true;
    start.distance = 0;

    while (openList.length > 0) {

        let bestIndex = 0;

        for (let i = 1; i < openList.length; i++) {

            const currentHeuristic =
                manhattanDistance(openList[i], end);

            const bestHeuristic =
                manhattanDistance(openList[bestIndex], end);

            if (currentHeuristic < bestHeuristic) {
                bestIndex = i;
            }
        }

        const current =
            openList.splice(bestIndex, 1)[0];

        visitedNodes.push(current);

        if (current === end) {
            break;
        }

        for (const neighbor of getNeighbors(current)) {

            if (
                neighbor.isWall ||
                neighbor.isVisited
            ) {
                continue;
            }

            neighbor.isVisited = true;

            neighbor.distance =
                current.distance + 1;

            neighbor.previousNode = current;

            openList.push(neighbor);
        }
    }

    return visitedNodes;
}


/* =====================================
   DIJKSTRA
===================================== */

function dijkstra(start, end) {

    const unvisitedNodes = [];
    const visitedNodes = [];

    start.distance = 0;

    for (let row = 0; row < rows; row++) {

        for (let col = 0; col < cols; col++) {

            const node = grid[row][col];

            if (!node.isWall) {
                unvisitedNodes.push(node);
            }
        }
    }

    while (unvisitedNodes.length > 0) {

        let closestIndex = 0;

        for (
            let i = 1;
            i < unvisitedNodes.length;
            i++
        ) {

            if (
                unvisitedNodes[i].distance <
                unvisitedNodes[closestIndex].distance
            ) {
                closestIndex = i;
            }
        }

        const current =
            unvisitedNodes.splice(closestIndex, 1)[0];

        if (current.distance === Infinity) {
            break;
        }

        current.isVisited = true;

        visitedNodes.push(current);

        if (current === end) {
            break;
        }

        for (const neighbor of getNeighbors(current)) {

            if (
                neighbor.isWall ||
                neighbor.isVisited
            ) {
                continue;
            }

            const newDistance =
                current.distance + 1;

            if (newDistance < neighbor.distance) {

                neighbor.distance = newDistance;

                neighbor.previousNode = current;
            }
        }
    }

    return visitedNodes;
}


/* =====================================
   A*
===================================== */

function aStar(start, end) {

    const openList = [start];
    const visitedNodes = [];

    start.gCost = 0;

    start.hCost =
        manhattanDistance(start, end);

    start.fCost =
        start.gCost + start.hCost;

    while (openList.length > 0) {

        let bestIndex = 0;

        for (let i = 1; i < openList.length; i++) {

            const current = openList[i];
            const best = openList[bestIndex];

            if (
                current.fCost < best.fCost ||
                (
                    current.fCost === best.fCost &&
                    current.hCost < best.hCost
                )
            ) {
                bestIndex = i;
            }
        }

        const current =
            openList.splice(bestIndex, 1)[0];

        if (current.isVisited) {
            continue;
        }

        current.isVisited = true;

        visitedNodes.push(current);

        if (current === end) {
            break;
        }

        for (const neighbor of getNeighbors(current)) {

            if (
                neighbor.isWall ||
                neighbor.isVisited
            ) {
                continue;
            }

            const newGCost =
                current.gCost + 1;

            if (newGCost < neighbor.gCost) {

                neighbor.gCost = newGCost;

                neighbor.hCost =
                    manhattanDistance(neighbor, end);

                neighbor.fCost =
                    neighbor.gCost + neighbor.hCost;

                neighbor.distance =
                    neighbor.gCost;

                neighbor.previousNode =
                    current;

                if (!openList.includes(neighbor)) {
                    openList.push(neighbor);
                }
            }
        }
    }

    return visitedNodes;
}


/* =====================================
   BIDIRECTIONAL A*
===================================== */

function bidirectionalAStar(start, end) {

    if (start === end) {
        start.previousNode = null;
        return [start];
    }

    // Run A* independently from both ends. Manhattan distance is
    // consistent for this four-direction, unit-cost grid, so each
    // search produces shortest distances to every reachable node.

    function searchFrom(source, target) {

        const openList = [source];
        const openSet = new Set([source]);
        const closedSet = new Set();

        const distances = new Map([[source, 0]]);
        const parents = new Map();

        const visitedNodes = [];

        while (openList.length > 0) {

            let bestIndex = 0;

            for (let i = 1; i < openList.length; i++) {

                const candidate = openList[i];
                const best = openList[bestIndex];

                const candidateG = distances.get(candidate);
                const bestG = distances.get(best);

                const candidateF =
                    candidateG + manhattanDistance(candidate, target);

                const bestF =
                    bestG + manhattanDistance(best, target);

                if (
                    candidateF < bestF ||
                    (candidateF === bestF && candidateG < bestG)
                ) {
                    bestIndex = i;
                }
            }

            const current =
                openList.splice(bestIndex, 1)[0];

            openSet.delete(current);

            if (closedSet.has(current)) {
                continue;
            }

            closedSet.add(current);
            visitedNodes.push(current);

            for (const neighbor of getNeighbors(current)) {

                if (
                    neighbor.isWall ||
                    closedSet.has(neighbor)
                ) {
                    continue;
                }

                const tentativeG =
                    distances.get(current) + 1;

                const knownG =
                    distances.get(neighbor) ?? Infinity;

                if (tentativeG < knownG) {

                    distances.set(neighbor, tentativeG);
                    parents.set(neighbor, current);

                    if (!openSet.has(neighbor)) {
                        openList.push(neighbor);
                        openSet.add(neighbor);
                    }
                }
            }
        }

        return {
            distances,
            parents,
            visitedNodes
        };
    }

    const forward = searchFrom(start, end);
    const backward = searchFrom(end, start);

    const visitedNodes = [
        ...new Set([
            ...forward.visitedNodes,
            ...backward.visitedNodes
        ])
    ];

    let meetingNode = null;
    let shortestDistance = Infinity;

    for (const [node, forwardDistance] of forward.distances) {

        const backwardDistance =
            backward.distances.get(node);

        if (backwardDistance === undefined) {
            continue;
        }

        const totalDistance =
            forwardDistance + backwardDistance;

        if (totalDistance < shortestDistance) {
            shortestDistance = totalDistance;
            meetingNode = node;
        }
    }

    if (meetingNode === null) {
        return visitedNodes;
    }

    // Rebuild start -> meeting node.

    const firstHalf = [];
    let current = meetingNode;

    while (current !== undefined) {

        firstHalf.push(current);

        if (current === start) {
            break;
        }

        current = forward.parents.get(current);
    }

    if (firstHalf[firstHalf.length - 1] !== start) {
        return visitedNodes;
    }

    firstHalf.reverse();

    // Rebuild meeting node -> end using the reverse search parents.

    const secondHalf = [];
    current = meetingNode;

    while (current !== end) {

        current = backward.parents.get(current);

        if (current === undefined) {
            return visitedNodes;
        }

        secondHalf.push(current);
    }

    const fullPath = [
        ...firstHalf,
        ...secondHalf
    ];

    // getShortestPath() follows previousNode from end back to start.

    for (let i = 0; i < fullPath.length; i++) {

        fullPath[i].previousNode =
            i === 0 ? null : fullPath[i - 1];
    }

    return visitedNodes;
}


/* =====================================
   SHORTEST PATH
===================================== */

function getShortestPath(start, end) {

    const path = [];

    let current = end;

    while (current) {

        path.push(current);

        if (current === start) {
            return path.reverse();
        }

        current = current.previousNode;
    }

    return [];
}


/* =====================================
   ALGORITHM INFO
===================================== */

const algorithmInfo = {

    "BFS": {
        icon: "BFS",
        hint: "Breadth-first exploration",
        color: "#4de8ff"
    },

    "DFS": {
        icon: "DFS",
        hint: "Depth-first exploration",
        color: "#a978ff"
    },

    "Greedy Best-First": {
        icon: "GBFS",
        hint: "Heuristic-guided search",
        color: "#ffd84d"
    },

    "Dijkstra": {
        icon: "DJK",
        hint: "Guaranteed shortest path",
        color: "#46e69a"
    },

    "A*": {
        icon: "A*",
        hint: "Heuristic + shortest path",
        color: "#ff83bd"
    },

    "Bidirectional A*": {
        icon: "Bi-A*",
        hint: "Searches from both directions",
        color: "#ff9f68"
    }

};


/* =====================================
   RUN ALGORITHM
===================================== */

function runAlgorithm(name, algorithmFunction) {

    if (isRunning) {
        return;
    }

    if (!startNode || !endNode) {

        showResult(
            "Missing nodes",
            "Select both Start and End nodes first.",
            "warning"
        );

        return;
    }

    resetSearch();

    isRunning = true;

    document.body.classList.add("running");

    gridOverlay.classList.add("show");

    setAlgorithmUI(name);

    const visitedNodes =
        algorithmFunction(startNode, endNode);

    const path =
        getShortestPath(startNode, endNode);

    updateStats(
        name,
        visitedNodes,
        path
    );

    if (path.length === 0) {

        showResult(
            "No path found",
            "The destination could not be reached.",
            "error"
        );

        animateVisited(visitedNodes);

        const timer = setTimeout(() => {

            finishRun();

        }, visitedNodes.length * 35 + 300);

        animationTimers.push(timer);

        return;
    }

    showResult(
        "Path found!",
        `${name} reached the destination.`,
        "success"
    );

    animateVisited(visitedNodes);

    animatePath(
        path,
        visitedNodes.length * 35
    );
}


/* =====================================
   ALGORITHM UI
===================================== */

function setAlgorithmUI(name) {

    const info = algorithmInfo[name];

    algorithm.textContent =
        `Algorithm: ${name}`;

    algorithmIcon.textContent =
        info.icon;

    algorithmHint.textContent =
        info.hint;

    algorithmIcon.style.color =
        info.color;

    algorithmIcon.style.borderColor =
        `${info.color}33`;

    algorithmIcon.style.background =
        `${info.color}12`;

    document
        .querySelectorAll(".algorithm-btn")
        .forEach(btn => btn.classList.remove("selected"));

    const buttonMap = {
        "BFS": visualizeBtn,
        "DFS": visualizeDfsBtn,
        "Greedy Best-First": visualizeGreedyBtn,
        "Dijkstra": visualizeDijkstraBtn,
        "A*": visualizeAstarBtn,
        "Bidirectional A*": visualizeBiAstarBtn
    };

    if (buttonMap[name]) {
        buttonMap[name].classList.add("selected");
    }
}


/* =====================================
   STATISTICS
===================================== */

function updateStats(name, visitedNodes, path) {

    algorithm.textContent =
        `Algorithm: ${name}`;

    visitedCount.textContent =
        visitedNodes.length;

    pathLength.textContent =
        path.length > 0
            ? path.length - 1
            : "-";
}


/* =====================================
   RESULT UI
===================================== */

function showResult(title, message, type) {

    const icons = {
        success: "✓",
        error: "×",
        warning: "!"
    };

    result.innerHTML = `
        <div class="result-icon">${icons[type] || "○"}</div>

        <div>
            <strong>${title}</strong>
            <span>${message}</span>
        </div>
    `;

    resultCard.style.borderColor =
        type === "success"
            ? "rgba(70,230,154,0.25)"
            : type === "error"
                ? "rgba(255,93,115,0.25)"
                : "rgba(255,216,77,0.2)";
}


/* =====================================
   VISUALIZE NODE
===================================== */

function visualizeNode(node) {

    if (
        !node.isStart &&
        !node.isEnd
    ) {

        node.element.classList.add("visited");
    }
}


/* =====================================
   VISUALIZE PATH
===================================== */

function visualizePath(node) {

    if (
        !node.isStart &&
        !node.isEnd
    ) {

        node.element.classList.remove("visited");

        node.element.classList.add("path");
    }
}


/* =====================================
   VISITED ANIMATION
===================================== */

function animateVisited(visitedNodes) {

    visitedNodes.forEach((node, index) => {

        const timer = setTimeout(() => {

            visualizeNode(node);

            if (index === visitedNodes.length - 1) {
                gridOverlay.classList.remove("show");
            }

        }, 35 * index);

        animationTimers.push(timer);
    });
}


/* =====================================
   PATH ANIMATION
===================================== */

function animatePath(path, delay) {

    path.forEach((node, index) => {

        const timer = setTimeout(() => {

            visualizePath(node);

            if (index === path.length - 1) {

                finishRun();
            }

        }, delay + 45 * index);

        animationTimers.push(timer);
    });
}


/* =====================================
   FINISH RUN
===================================== */

function finishRun() {

    isRunning = false;

    document.body.classList.remove("running");

    gridOverlay.classList.remove("show");
}


/* =====================================
   CLEAR TIMERS
===================================== */

function clearAnimationTimers() {

    animationTimers.forEach(timer => {
        clearTimeout(timer);
    });

    animationTimers = [];
}


/* =====================================
   RESET NODE SEARCH
===================================== */

function resetNodeSearch(node) {

    node.isVisited = false;

    node.previousNode = null;

    node.distance = Infinity;

    node.gCost = Infinity;

    node.hCost = 0;

    node.fCost = Infinity;

    node.element.classList.remove(
        "visited",
        "path"
    );
}


/* =====================================
   RESET SEARCH
===================================== */

function resetSearch() {

    clearAnimationTimers();

    for (let row = 0; row < rows; row++) {

        for (let col = 0; col < cols; col++) {

            resetNodeSearch(
                grid[row][col]
            );
        }
    }

    isRunning = false;

    document.body.classList.remove("running");

    gridOverlay.classList.remove("show");
}


/* =====================================
   CLEAR PATH
===================================== */

function clearPath() {

    if (isRunning) {
        return;
    }

    resetSearch();

    result.innerHTML = `
        <div class="result-icon">○</div>

        <div>
            <strong>Ready to visualize</strong>
            <span>Place your start and end nodes.</span>
        </div>
    `;

    resultCard.style.borderColor =
        "rgba(255,255,255,0.08)";

    algorithm.textContent =
        "Algorithm: -";

    algorithmIcon.textContent =
        "—";

    algorithmHint.textContent =
        "Select an algorithm to begin";

    visitedCount.textContent = "-";

    pathLength.textContent = "-";

    document
        .querySelectorAll(".algorithm-btn")
        .forEach(btn =>
            btn.classList.remove("selected")
        );
}


/* =====================================
   RESET GRID
===================================== */

function resetGrid() {

    clearAnimationTimers();

    for (let row = 0; row < rows; row++) {

        for (let col = 0; col < cols; col++) {

            const node = grid[row][col];

            node.isWall = false;
            node.isVisited = false;

            node.isStart = false;
            node.isEnd = false;

            node.distance = Infinity;

            node.gCost = Infinity;
            node.hCost = 0;
            node.fCost = Infinity;

            node.previousNode = null;

            node.element.className = "node";
        }
    }

    startNode = null;
    endNode = null;

    mode = "wall";

    isRunning = false;
    isMouseDown = false;

    document.body.classList.remove("running");

    setMode("wall");

    clearPath();
}


/* =====================================
   GUARANTEED PATH
===================================== */

function createGuaranteedPath() {

    if (!startNode || !endNode) {
        return;
    }

    let row = startNode.row;
    let col = startNode.col;

    while (
        row !== endNode.row ||
        col !== endNode.col
    ) {

        const node = grid[row][col];

        if (
            !node.isStart &&
            !node.isEnd
        ) {

            node.isWall = false;

            node.element.classList.remove(
                "wall"
            );
        }

        if (
            row !== endNode.row &&
            col !== endNode.col
        ) {

            if (Math.random() < 0.5) {

                row +=
                    row < endNode.row
                        ? 1
                        : -1;

            } else {

                col +=
                    col < endNode.col
                        ? 1
                        : -1;
            }

        } else if (
            row !== endNode.row
        ) {

            row +=
                row < endNode.row
                    ? 1
                    : -1;

        } else {

            col +=
                col < endNode.col
                    ? 1
                    : -1;
        }
    }

    endNode.isWall = false;

    endNode.element.classList.remove(
        "wall"
    );
}


/* =====================================
   RANDOM MAZE
===================================== */

function generateRandomMaze() {

    if (isRunning) {
        return;
    }

    clearAnimationTimers();

    for (let row = 0; row < rows; row++) {

        for (let col = 0; col < cols; col++) {

            const node = grid[row][col];

            resetNodeSearch(node);

            if (
                node.isStart ||
                node.isEnd
            ) {

                node.isWall = false;

                node.element.classList.remove(
                    "wall"
                );

                continue;
            }

            node.isWall =
                Math.random() < 0.3;

            node.element.classList.toggle(
                "wall",
                node.isWall
            );
        }
    }

    createGuaranteedPath();

    showResult(
        "Maze generated",
        "A random maze with a guaranteed path.",
        "success"
    );

    algorithm.textContent =
        "Algorithm: -";

    visitedCount.textContent = "-";

    pathLength.textContent = "-";

    isRunning = false;
}


/* =====================================
   MODE
===================================== */

function setMode(newMode) {

    mode = newMode;

    const modeNames = {
        wall: "Wall",
        start: "Start",
        end: "End"
    };

    const name = modeNames[newMode];

    modeStatus.innerHTML = `
        <span class="mode-indicator"></span>
        Mode: ${name}
    `;

    modeValue.textContent = name;

    document
        .querySelectorAll(".tool-btn")
        .forEach(btn =>
            btn.classList.remove("active")
        );

    if (newMode === "wall") {
        wallBtn.classList.add("active");
    }

    if (newMode === "start") {
        startBtn.classList.add("active");
    }

    if (newMode === "end") {
        endBtn.classList.add("active");
    }
}


/* =====================================
   BUTTON EVENTS
===================================== */

wallBtn.addEventListener(
    "click",
    () => {

        if (isRunning) return;

        setMode("wall");
    }
);


startBtn.addEventListener(
    "click",
    () => {

        if (isRunning) return;

        setMode("start");
    }
);


endBtn.addEventListener(
    "click",
    () => {

        if (isRunning) return;

        setMode("end");
    }
);


/* =====================================
   ALGORITHM COMPARISON
===================================== */

function compareAlgorithms() {

    if (isRunning) {
        return;
    }

    if (!startNode || !endNode) {

        showResult(
            "Missing nodes",
            "Select both Start and End nodes first.",
            "warning"
        );

        return;
    }

    const algorithms = [
        ["BFS", bfs],
        ["DFS", dfs],
        ["Greedy Best-First", greedyBestFirstSearch],
        ["Dijkstra", dijkstra],
        ["A*", aStar],
        ["Bidirectional A*", bidirectionalAStar]
    ];

    // Save every search-related value and visual class so comparing
    // algorithms does not erase or alter the user's current grid.

    const savedNodes = grid.flat().map(node => ({

        node,

        isVisited: node.isVisited,
        distance: node.distance,

        gCost: node.gCost,
        hCost: node.hCost,
        fCost: node.fCost,

        previousNode: node.previousNode,

        className: node.element.className
    }));

    const results = [];

    compareAlgorithmsBtn.disabled = true;
    compareAlgorithmsBtn.textContent = "Comparing...";

    comparisonTableBody.replaceChildren();

    try {

        for (const [name, algorithmFunction] of algorithms) {

            // Reset only algorithm data. Do not call resetSearch(),
            // because that also changes animation/UI state.

            for (const node of grid.flat()) {

                node.isVisited = false;

                node.distance = Infinity;

                node.gCost = Infinity;
                node.hCost = 0;
                node.fCost = Infinity;

                node.previousNode = null;
            }

            const startTime = performance.now();

            let visitedNodes = [];
            let path = [];
            let error = null;

            try {

                visitedNodes =
                    algorithmFunction(startNode, endNode) || [];

                path =
                    getShortestPath(startNode, endNode);

            } catch (algorithmError) {

                error = algorithmError;

                console.error(
                    `${name} comparison failed:`,
                    algorithmError
                );
            }

            results.push({

                name,

                time: performance.now() - startTime,

                visited: visitedNodes.length,

                pathLength:
                    path.length > 0
                        ? path.length - 1
                        : null,

                found: path.length > 0,

                error
            });
        }

    } finally {

        // Restore the exact state that existed before comparison.

        for (const saved of savedNodes) {

            saved.node.isVisited = saved.isVisited;

            saved.node.distance = saved.distance;

            saved.node.gCost = saved.gCost;
            saved.node.hCost = saved.hCost;
            saved.node.fCost = saved.fCost;

            saved.node.previousNode = saved.previousNode;

            saved.node.element.className = saved.className;
        }

        compareAlgorithmsBtn.disabled = false;

        compareAlgorithmsBtn.textContent = "Compare Algorithms";
    }

    for (const item of results) {

        const tr = document.createElement("tr");

        const values = [

            item.name,

            item.time.toFixed(3),

            String(item.visited),

            item.pathLength === null
                ? "—"
                : String(item.pathLength),

            item.error
                ? "Error"
                : item.found
                    ? "Path found"
                    : "No path"
        ];

        values.forEach((value, index) => {

            const td = document.createElement("td");

            td.textContent = value;

            if (index === 4) {

                td.className =
                    item.error || !item.found
                        ? "comparison-failure"
                        : "comparison-success";
            }

            tr.appendChild(td);
        });

        comparisonTableBody.appendChild(tr);
    }

    comparisonResults.hidden = false;
}


compareAlgorithmsBtn.addEventListener(
    "click",
    compareAlgorithms
);


closeComparisonBtn.addEventListener(
    "click",
    () => {
        comparisonResults.hidden = true;
    }
);


/* =====================================
   ALGORITHM BUTTONS
===================================== */

visualizeBtn.addEventListener(
    "click",
    () => runAlgorithm("BFS", bfs)
);


visualizeDfsBtn.addEventListener(
    "click",
    () => runAlgorithm("DFS", dfs)
);


visualizeGreedyBtn.addEventListener(
    "click",
    () => runAlgorithm(
        "Greedy Best-First",
        greedyBestFirstSearch
    )
);


visualizeDijkstraBtn.addEventListener(
    "click",
    () => runAlgorithm(
        "Dijkstra",
        dijkstra
    )
);


visualizeAstarBtn.addEventListener(
    "click",
    () => runAlgorithm(
        "A*",
        aStar
    )
);


visualizeBiAstarBtn.addEventListener(
    "click",
    () => runAlgorithm(
        "Bidirectional A*",
        bidirectionalAStar
    )
);


/* =====================================
   GRID CONTROLS
===================================== */

randomMazeBtn.addEventListener(
    "click",
    generateRandomMaze
);


clearBtn.addEventListener(
    "click",
    clearPath
);


resetBtn.addEventListener(
    "click",
    resetGrid
);


/* =====================================
   MOUSE EVENTS
===================================== */

document.addEventListener(
    "mouseup",
    () => {
        isMouseDown = false;
    }
);


/* =====================================
   CREATE GRID
===================================== */

for (let row = 0; row < rows; row++) {

    grid[row] = [];

    for (let col = 0; col < cols; col++) {

        const node =
            createNode(row, col);

        grid[row][col] = node;

        const nodeElement =
            document.createElement("div");

        nodeElement.classList.add(
            "node"
        );

        node.element =
            nodeElement;


        /* Mouse down */

        nodeElement.addEventListener(
            "mousedown",
            event => {

                event.preventDefault();

                if (isRunning) {
                    return;
                }

                isMouseDown = true;


                /* WALL */

                if (mode === "wall") {

                    if (
                        node.isStart ||
                        node.isEnd
                    ) {
                        return;
                    }

                    wallAction =
                        !node.isWall;

                    node.isWall =
                        wallAction;

                    nodeElement.classList.toggle(
                        "wall",
                        node.isWall
                    );
                }


                /* START */

                else if (mode === "start") {

                    if (
                        node.isWall ||
                        node.isEnd
                    ) {
                        return;
                    }

                    if (startNode) {

                        startNode.isStart = false;

                        startNode.element.classList.remove(
                            "start"
                        );
                    }

                    startNode = node;

                    node.isStart = true;

                    node.isWall = false;

                    nodeElement.classList.add(
                        "start"
                    );
                }


                /* END */

                else if (mode === "end") {

                    if (
                        node.isWall ||
                        node.isStart
                    ) {
                        return;
                    }

                    if (endNode) {

                        endNode.isEnd = false;

                        endNode.element.classList.remove(
                            "end"
                        );
                    }

                    endNode = node;

                    node.isEnd = true;

                    node.isWall = false;

                    nodeElement.classList.add(
                        "end"
                    );
                }
            }
        );


        /* Mouse enter */

        nodeElement.addEventListener(
            "mouseenter",
            () => {

                if (
                    !isMouseDown ||
                    isRunning ||
                    mode !== "wall"
                ) {
                    return;
                }

                if (
                    node.isStart ||
                    node.isEnd
                ) {
                    return;
                }

                node.isWall =
                    wallAction;

                nodeElement.classList.toggle(
                    "wall",
                    node.isWall
                );
            }
        );


        gridElement.appendChild(
            nodeElement
        );
    }
}


/* =====================================
   INITIAL STATE
===================================== */

setMode("wall");